import AdS5CFT4.Perturbative.IIBCutAngularPoles

/-! True round S8 two-beam scattering angle moments in nine
spatial dimensions, independently of the meromorphic string
amplitude. The known measure pushforward is sin^7θ dθ times the
real S7 area. Exact cosine substitution gives the polynomial
density (1−x²)^3 dx. All even moments retain original absolute
sphere area, rather than imposing a convenient partial-wave norm. -/
noncomputable section
namespace AdS5CFT4.Protected.StringPole
open MeasureTheory Real Set Finset Filter
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure)
open AdS5CFT4.Perturbative.IIBCut
open scoped Interval ENNReal RealInnerProductSpace
local instance : IsFiniteMeasure sphere8Measure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure Ambient9).toSphere))

def momentDen(n:ℕ):ℝ:=(2*n+1)*(2*n+3)*(2*n+5)*(2*n+7)
def angularCosMoment(n:ℕ):ℝ:=∫θ in (0:ℝ)..π,sin θ^7*cos θ^(2*n)

lemma actual_cos_substitution(n:ℕ):
 angularCosMoment n=∫x in (-1:ℝ)..1,x^(2*n)*(1-x^2)^3:=by
 unfold angularCosMoment
 have H:=@integral_sin_pow_odd_mul_cos_pow 0 π 3 (2*n)
 simpa using H

lemma cosine_polynomial(n:ℕ)(x:ℝ):
 x^(2*n)*(1-x^2)^3=x^(2*n)-3*x^(2*n+2)+3*x^(2*n+4)-x^(2*n+6):=by
 simp only [pow_add]
 ring

lemma integrate_even_mon(k:ℕ):(∫x in (-1:ℝ)..1,x^(2*k))=2/(2*k+1):=by
 rw [integral_pow]
 push_cast
 rw [one_pow,pow_add,pow_mul]
 norm_num

theorem cosine_moment_exact(n:ℕ):angularCosMoment n=96/momentDen n:=by
 rw [actual_cos_substitution]
 simp_rw [cosine_polynomial]
 have I(k:ℕ):IntervalIntegrable (fun x:ℝ=>x^k) volume (-1) 1:=(continuous_id.pow k).intervalIntegrable _ _
 have J(k:ℕ):IntervalIntegrable (fun x:ℝ=>3*x^k) volume (-1) 1:=(I k).const_mul _
 rw [intervalIntegral.integral_sub (((I _).sub (J _)).add (J _)) (I _),
   intervalIntegral.integral_add ((I _).sub (J _)) (J _),
   intervalIntegral.integral_sub (I _) (J _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
 rw [integrate_even_mon]
 rw [show 2*n+2=2*(n+1) by omega,show 2*n+4=2*(n+2) by omega,show 2*n+6=2*(n+3) by omega]
 rw [integrate_even_mon,integrate_even_mon,integrate_even_mon]
 unfold momentDen
 push_cast
 have A:0<(2*(n:ℝ)+1):=by positivity
 have B:0<(2*(n:ℝ)+3):=by positivity
 have C:0<(2*(n:ℝ)+5):=by positivity
 have D:0<(2*(n:ℝ)+7):=by positivity
 field_simp [A.ne',B.ne',C.ne',D.ne']
 <;>ring

def cosCoord(u:Ambient9)(ω:Sphere8):ℝ:=inner ℝ u ω.val
lemma coordinate_continuous(u:Ambient9):Continuous (cosCoord u):=
 (innerSL ℝ u).continuous.comp continuous_subtype_val
lemma coordinate_bound(u:Ambient9)(hu:‖u‖=1)(ω:Sphere8):|cosCoord u ω|≤1:=by
 have H:‖ω.val‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using ω.property
 simpa [cosCoord,hu,H] using abs_real_inner_le_norm u ω.val

lemma sphere_even_integrable(u:Ambient9)(hu:‖u‖=1)(n:ℕ):
 Integrable (fun ω:Sphere8=>(cosCoord u ω)^(2*n)) sphere8Measure:=by
 apply Integrable.of_bound ((coordinate_continuous u).pow _).aestronglyMeasurable 1
 exact Eventually.of_forall (fun ω=>by
  change ‖(cosCoord u ω)^(2*n)‖≤1
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (coordinate_bound u hu ω))

lemma sin_cos_nonnegative(n:ℕ){θ:ℝ}(H:θ∈Ioo (0:ℝ) π):0≤sin θ^7*cos θ^(2*n):=by
 apply mul_nonneg (pow_nonneg (sin_pos_of_pos_of_lt_pi H.1 H.2).le _)
 rw [pow_mul]
 exact pow_nonneg (sq_nonneg _) _

lemma angular_enneven(n:ℕ):
 angularMoment (fun x=>ENNReal.ofReal (x^(2*n)))=ENNReal.ofReal (angularCosMoment n):=by
 unfold angularMoment angularCosMoment
 have I:IntegrableOn (fun θ:ℝ=>sin θ^7*cos θ^(2*n)) (Ioo 0 π):=
  (((continuous_sin.pow 7).mul (continuous_cos.pow _)).intervalIntegrable 0 π).1.mono_set Ioo_subset_Ioc_self
 rw [intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo,
  ofReal_integral_eq_lintegral_ofReal I
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun θ hθ=>sin_cos_nonnegative n hθ))]
 apply lintegral_congr_ae
 filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
 rw [←ENNReal.ofReal_mul (pow_nonneg (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le _)]

def sphereMoment(u:Ambient9)(n:ℕ):ℝ:=∫ω:Sphere8,(cosCoord u ω)^(2*n) ∂sphere8Measure

theorem actual_sphere_even_moment(u:Ambient9)(hu:‖u‖=1)(n:ℕ):
 sphereMoment u n=(π^4/3)*(96/momentDen n):=by
 have K:=actual_sphere_angular_measure u hu (fun x=>ENNReal.ofReal (x^(2*n)))
  ((continuous_id.pow (2*n)).measurable.ennreal_ofReal)
 rw [area7_exact,angular_enneven,cosine_moment_exact,←ENNReal.ofReal_mul (by positivity)] at K
 have J: (∫⁻ω:Sphere8,ENNReal.ofReal ((cosCoord u ω)^(2*n)) ∂sphere8Measure)=ENNReal.ofReal (sphereMoment u n):=by
  rw [sphereMoment,ofReal_integral_eq_lintegral_ofReal (sphere_even_integrable u hu n)]
  exact Eventually.of_forall (fun ω=>by
   change 0≤(cosCoord u ω)^(2*n)
   rw [pow_mul];exact pow_nonneg (sq_nonneg _) _)
 change (∫⁻ω:Sphere8,ENNReal.ofReal ((cosCoord u ω)^(2*n)) ∂sphere8Measure)=_ at K
 rw [J] at K
 have H:0≤sphereMoment u n:=by
  unfold sphereMoment
  apply integral_nonneg
  intro ω
  change 0≤(cosCoord u ω)^(2*n)
  rw [pow_mul];exact pow_nonneg (sq_nonneg _) _
 have P:0≤(π^4/3)*(96/momentDen n):=by unfold momentDen;positivity
 exact (ENNReal.ofReal_eq_ofReal_iff H P).mp K

def normalizedMoment(u:Ambient9)(n:ℕ):ℝ:=sphereMoment u n/(32*π^4/105)

theorem normalized_even_moment(u:Ambient9)(hu:‖u‖=1)(n:ℕ):
 normalizedMoment u n=105/momentDen n:=by
 rw [normalizedMoment,actual_sphere_even_moment u hu]
 have P:π≠0:=pi_ne_zero
 field_simp [P]
 <;>ring

#print axioms cosine_moment_exact
#print axioms actual_sphere_even_moment
#print axioms normalized_even_moment
end AdS5CFT4.Protected.StringPole
