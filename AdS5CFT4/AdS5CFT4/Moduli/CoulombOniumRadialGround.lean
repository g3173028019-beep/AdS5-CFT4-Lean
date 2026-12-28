import AdS5CFT4.Moduli.CoulombOniumFactorization
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Actual normalizable ground function on the transformed s-wave
half-line, including measured normalization, improper boundary
control, and attainment of the radial form lower bound. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombOnium
open Real Filter Set MeasureTheory
open scoped Topology
def expMoment(k:ℕ)(lam r:ℝ):ℝ:=r^k*exp (-(lam*r))
theorem expMoment_int(k:ℕ){lam:ℝ}(lp:0<lam):
 IntegrableOn (expMoment k lam) (Ioi 0):=by
 have H:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=(1:ℝ)) (s:=(k:ℝ)) (b:=lam)
  (by linarith [Nat.cast_nonneg (α:=ℝ) k]:-1<(k:ℝ)) (by norm_num) lp
 change IntegrableOn (fun r:ℝ=>r^k*exp (-(lam*r))) (Ioi 0)
 simpa only [Real.rpow_natCast,Real.rpow_one,neg_mul] using H
theorem expMoment_integral(k:ℕ){lam:ℝ}(lp:0<lam):
 (∫r in Ioi (0:ℝ),expMoment k lam r)=(k.factorial:ℝ)/lam^(k+1):=by
 have H:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(k:ℝ)+1) (r:=lam) (by positivity) lp
 have K:(k:ℝ)+1-1=k:=by ring
 rw [K,Real.Gamma_nat_eq_factorial,←Nat.cast_succ,Real.rpow_natCast] at H
 simp only [Real.rpow_natCast] at H
 unfold expMoment
 rw [H]
 simp only [pow_succ]
 ring
theorem expMoment_top(k:ℕ){lam:ℝ}(lp:0<lam):Tendsto (expMoment k lam) atTop (𝓝 0):=by
 change Tendsto (fun r:ℝ=>r^k*exp (-(lam*r))) atTop (𝓝 0)
 simpa only [Real.rpow_natCast,neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) lam lp
def rawU(a r:ℝ):ℝ:=r*exp (-a*r)
def rawD(a r:ℝ):ℝ:=(1-a*r)*exp (-a*r)
def rawDD(a r:ℝ):ℝ:=(a^2*r-2*a)*exp (-a*r)
theorem rawU_jet(a r:ℝ):HasDerivAt (rawU a) (rawD a r) r:=by
 have H:=(hasDerivAt_id r).mul (((hasDerivAt_id r).const_mul (-a)).exp)
 apply H.congr_deriv
 unfold rawD
 simp
 ring
theorem rawD_jet(a r:ℝ):HasDerivAt (rawD a) (rawDD a r) r:=by
 have H:=(((hasDerivAt_id r).const_mul a).const_sub 1).mul (((hasDerivAt_id r).const_mul (-a)).exp)
 apply H.congr_deriv
 unfold rawDD
 simp
 ring
theorem exact_reduced_Eigen{μ κ:ℝ}(mp:0<μ){r:ℝ}(rp:0<r):
 -rawDD (μ*κ) r/(2*μ)-κ*rawU (μ*κ) r/r=energy0 μ κ*rawU (μ*κ) r:=by
 unfold rawDD rawU energy0
 field_simp [mp.ne',rp.ne']
 ring
def normalization(a:ℝ):ℝ:=sqrt (4*a^3)
def groundU(a r:ℝ):ℝ:=normalization a*rawU a r
def groundD(a r:ℝ):ℝ:=normalization a*rawD a r
theorem groundU_jet(a r:ℝ):HasDerivAt (groundU a) (groundD a r) r:=
 (rawU_jet a r).const_mul _
lemma normalization_sq{a:ℝ}(ap:0<a):normalization a^2=4*a^3:=by
 unfold normalization
 rw [sq_sqrt (by positivity)]
theorem ground_normDensity(a r:ℝ):
 normDensity (groundU a) r=normalization a^2*expMoment 2 (2*a) r:=by
 unfold normDensity groundU rawU expMoment
 rw [mul_pow,mul_pow,←Real.exp_nat_mul]
 congr 2
 ring
theorem ground_norm_integrable{a:ℝ}(ap:0<a):IntegrableOn (normDensity (groundU a)) (Ioi 0):=by
 have E:normDensity (groundU a)=fun r=>normalization a^2*expMoment 2 (2*a) r:=
  funext (ground_normDensity a)
 rw [E]
 exact (expMoment_int 2 (mul_pos (by norm_num) ap)).const_mul _
theorem actual_ground_norm{a:ℝ}(ap:0<a):radialNorm (groundU a)=1:=by
 unfold radialNorm
 simp_rw [ground_normDensity]
 rw [integral_const_mul,expMoment_integral 2 (mul_pos (by norm_num) ap),normalization_sq ap]
 norm_num
 field_simp [ap.ne']
 <;>ring
theorem ground_excess_zero(μ κ:ℝ){r:ℝ}(rp:0<r):
 excess μ κ (groundU (μ*κ)) (groundD (μ*κ)) r=0:=by
 unfold excess groundU groundD rawU rawD drift
 have H:normalization (μ*κ)*((1-μ*κ*r)*exp (-(μ*κ)*r))-
   (1/r-μ*κ)*(normalization (μ*κ)*(r*exp (-(μ*κ)*r)))=0:=by
  field_simp [rp.ne']
  ring
 rw [H]
 simp
theorem ground_density_exp{μ κ:ℝ}(mp:0<μ)(r:ℝ):
 radialDensity μ κ (groundU (μ*κ)) (groundD (μ*κ)) r=
  (normalization (μ*κ)^2/(2*μ))*expMoment 0 (2*(μ*κ)) r+
  (-2*κ*normalization (μ*κ)^2)*expMoment 1 (2*(μ*κ)) r+
  (normalization (μ*κ)^2*(μ*κ)^2/(2*μ))*expMoment 2 (2*(μ*κ)) r:=by
 unfold radialDensity groundU groundD rawU rawD expMoment
 simp only [mul_pow,←Real.exp_nat_mul,pow_zero,pow_one,Nat.cast_ofNat]
 have E:(2:ℝ)* (-(μ*κ)*r)=-(2*(μ*κ))*r:=by ring
 simp_rw [E]
 by_cases rn:r=0
 · subst r;simp <;>ring
 · field_simp [mp.ne',rn];ring
theorem ground_form_integrable{μ κ:ℝ}(mp:0<μ)(kp:0<κ):
 IntegrableOn (radialDensity μ κ (groundU (μ*κ)) (groundD (μ*κ))) (Ioi 0):=by
 have A:0<2*(μ*κ):=by positivity
 have E:radialDensity μ κ (groundU (μ*κ)) (groundD (μ*κ))=
  fun r=>(normalization (μ*κ)^2/(2*μ))*expMoment 0 (2*(μ*κ)) r+
  (-2*κ*normalization (μ*κ)^2)*expMoment 1 (2*(μ*κ)) r+
  (normalization (μ*κ)^2*(μ*κ)^2/(2*μ))*expMoment 2 (2*(μ*κ)) r:=funext (ground_density_exp mp)
 rw [E]
 exact (((expMoment_int 0 A).const_mul _).add ((expMoment_int 1 A).const_mul _)).add ((expMoment_int 2 A).const_mul _)
theorem ground_surface_exp(μ κ r:ℝ):
 surface μ κ (groundU (μ*κ)) r=
  (normalization (μ*κ)^2/(2*μ))*(expMoment 1 (2*(μ*κ)) r-(μ*κ)*expMoment 2 (2*(μ*κ)) r):=by
 unfold surface groundU rawU drift expMoment
 simp only [mul_pow,←Real.exp_nat_mul,pow_one,Nat.cast_ofNat]
 have E:(2:ℝ)* (-(μ*κ)*r)=-(2*(μ*κ))*r:=by ring
 rw [E]
 by_cases rn:r=0
 · subst r;simp
 · field_simp [rn] <;>ring
theorem ground_admissible{μ κ:ℝ}(mp:0<μ)(kp:0<κ):
 Admissible μ κ (groundU (μ*κ)) (groundD (μ*κ)):=by
 have A:0<μ*κ:=mul_pos mp kp
 have Q:0<2*(μ*κ):=by positivity
 have E:surface μ κ (groundU (μ*κ))=
   fun r=>(normalization (μ*κ)^2/(2*μ))*(expMoment 1 (2*(μ*κ)) r-(μ*κ)*expMoment 2 (2*(μ*κ)) r):=
   funext (ground_surface_exp μ κ)
 refine ⟨(fun r _=>groundU_jet _ r),ground_form_integrable mp kp,ground_norm_integrable A,?_,?_,?_,?_⟩
 · apply (integrableOn_congr_fun (f:=excess μ κ (groundU (μ*κ)) (groundD (μ*κ))) (g:=fun _=>0) (fun r hr=>ground_excess_zero μ κ hr) measurableSet_Ioi).mpr
   exact integrableOn_zero
 · have C:Continuous (surface μ κ (groundU (μ*κ))):=by
    rw [E]
    unfold expMoment
    fun_prop
   exact C.continuousAt.continuousWithinAt
 · rw [E]
   simp [expMoment]
 · rw [E]
   simpa using ((expMoment_top 1 Q).sub ((expMoment_top 2 Q).const_mul (μ*κ))).const_mul (normalization (μ*κ)^2/(2*μ))
theorem actual_ground_attainment{μ κ:ℝ}(mp:0<μ)(kp:0<κ):
 radialForm μ κ (groundU (μ*κ)) (groundD (μ*κ))=energy0 μ κ:=by
 have H:=true_radial_factorization mp _ _ (ground_admissible mp kp)
 rw [actual_ground_norm (mul_pos mp kp),mul_one] at H
 have E:(∫r in Ioi (0:ℝ),excess μ κ (groundU (μ*κ)) (groundD (μ*κ)) r)=0:=by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr=>ground_excess_zero μ κ hr),integral_zero]
 linarith only [H,E]
def normalizedRadialEnergies(μ κ:ℝ):Set ℝ:=
 {E|∃u v:ℝ→ℝ,Admissible μ κ u v∧radialNorm u=1∧E=radialForm μ κ u v}
theorem actual_radial_ground_least{μ κ:ℝ}(mp:0<μ)(kp:0<κ):
 IsLeast (normalizedRadialEnergies μ κ) (energy0 μ κ):=by
 refine ⟨⟨_,_,ground_admissible mp kp,actual_ground_norm (mul_pos mp kp),(actual_ground_attainment mp kp).symm⟩,?_⟩
 rintro E ⟨u,v,A,N,rfl⟩
 have H:=actual_radial_lower_bound mp u v A
 rw [N,mul_one] at H
 exact H
#print axioms exact_reduced_Eigen
#print axioms actual_ground_norm
#print axioms actual_radial_ground_least
end AdS5CFT4.Moduli.CoulombOnium
