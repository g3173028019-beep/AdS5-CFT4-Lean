import AdS5CFT4.Localization.MixedF1HessianTonelli
import AdS5CFT4.Localization.WilsonChiralDisk
import AdS5CFT4.Localization.DefectScalarAbel
import AdS5CFT4.Localization.PlanarDefect
/-! The leading tree F1 mixed bulk-to-defect source. Physical inputs:
unit-normalized Δ=2 chiral scalar KK mode, linearized metric vertex
as in WilsonChiralDisk, S5 scalar angular source as in DefectScalarAbel,
and the protected planar gauge Ward coefficient (2410.08273 Eq.2.46).
The genuine signed Hessian integral has already been evaluated,
so no boundary contact term is assumed to vanish. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.MixedF1

/-- Harmonic of the unit null polarization (e6+i e5)/√2, divided
by its value on the straight line. -/
def harmonicRatio(φ:ℝ):ℂ:=((cos φ:ℂ)+Complex.I*(sin φ:ℂ))^2
theorem angular_variation:HasDerivAt harmonicRatio (2*Complex.I) 0:=by
  have A:=((Real.hasDerivAt_cos (0:ℝ)).ofReal_comp).add (((Real.hasDerivAt_sin (0:ℝ)).ofReal_comp).const_mul Complex.I)
  convert A.pow 2 using 1
  · rfl
  · simp

/-- L=√λ is the physical F1 tension parameter. This is the J=2
unit chiral mode normalization of WilsonChiralDisk (the constant
Y2=1/2 included). -/
def sourceK(L N:ℝ):ℝ:=3*(sqrt 2)*L/(16*π*N)
def defectNorm(L:ℝ):ℝ:=sqrt (L/(2*π^2))
/-- Metric −½ trace coefficient and total covariant Hessian on
the straight totally geodesic AdS₂ embedding, where
Δ_{AdS₂}=z² Δ_flat. -/
def mixedRaw(L N r a:ℝ):ℂ:=
  (sourceK L N:ℂ)*(2*Complex.I)*
    ((((4/3:ℝ)*(∫p,orig r a p ∂μp)-(2/3:ℝ)*(∫p,hessMix r a p ∂μp))/π:ℝ):ℂ)
def mixedUnit(L N r a:ℝ):ℂ:=mixedRaw L N r a/(defectNorm L:ℂ)
theorem defectNorm_eq{L:ℝ}(H:0<L):defectNorm L=sqrt L/(sqrt 2 * π):=by
  unfold defectNorm
  rw [sqrt_div H.le,sqrt_mul (by norm_num : (0:ℝ)≤2),sqrt_sq pi_pos.le]
theorem actual_raw{r:ℝ}(R:0<r)(a L N:ℝ):
    mixedRaw L N r a=Complex.I*((sqrt 2 * L/(4*π*N*r*(r^2+a^2)):ℝ):ℂ):=by
  unfold mixedRaw sourceK
  rw [actual_mixed R a,hessMix_actual R a]
  have E:3*sqrt 2*L/(16*π*N)*2*((4/3:ℝ)*(π/(2*r*(r^2+a^2)))-(2/3:ℝ)*0)/π=
      sqrt 2*L/(4*π*N*r*(r^2+a^2)):=by
    by_cases H:N=0
    · simp [H]
    · field_simp [R.ne',H,pi_ne_zero,show r^2+a^2≠0 by positivity];ring
  push_cast
  have T:=congrArg (fun x:ℝ↦Complex.I*(x:ℂ)) E
  push_cast at T
  linear_combination (norm:=ring_nf) T
theorem actual_normalized{L N r:ℝ}(H:0<L)(M:0<N)(R:0<r)(a:ℝ):
    mixedUnit L N r a=Complex.I*((sqrt L/(2*N*r*(r^2+a^2)):ℝ):ℂ):=by
  unfold mixedUnit
  rw [actual_raw R,defectNorm_eq H]
  have A:0<r^2+a^2:=by positivity
  have sqL:(sqrt L)^2=L:=sq_sqrt H.le
  have sq2:(sqrt (2:ℝ))^2=2:=sq_sqrt (by norm_num)
  rw [mul_div_assoc,←Complex.ofReal_div]
  congr 1
  apply Complex.ofReal_inj.mpr
  field_simp [M.ne',R.ne',A.ne',(sqrt_pos.mpr H).ne',pi_ne_zero]
  nlinarith only [sqL,sq2,congrArg (fun x:ℝ↦x*L) sq2]
def bulkDefectCoeff(L N:ℝ):ℝ:=sqrt L/N
theorem physical_shape{L N r:ℝ}(H:0<L)(M:0<N)(R:0<r)(a:ℝ):
    mixedUnit L N r a=(bulkDefectCoeff L N:ℂ)*(Complex.I/2)/((r*(r^2+a^2):ℝ):ℂ):=by
  rw [actual_normalized H M R]
  unfold bulkDefectCoeff
  push_cast
  have A:0<r^2+a^2:=by positivity
  field_simp [show (N:ℂ)≠0 by exact_mod_cast M.ne',show (r:ℂ)≠0 by exact_mod_cast R.ne',show (r:ℂ)^2+(a:ℂ)^2≠0 by exact_mod_cast A.ne']

/-- Gauge expression b₂,₁²= L I₂(L)/(N² I₁(L)) is equivalent to
4π² B/N², with B the actual measured planar Gaussian response.
Only the identification with the physical protected coefficient is input. -/
def gaugeCoeffSq(N lam:ℝ):ℝ:=4*π^2/N^2*circleResponse (fun l↦besselRatio (l/4)) lam
theorem independent_gauge_limit{N:ℝ}(M:0<N):
    Tendsto (fun lam:ℝ↦gaugeCoeffSq N lam/sqrt lam) atTop (𝓝 (1/N^2)):=by
  have J: Tendsto (fun lam:ℝ↦(sqrt lam)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop
  have K:=((planar_response_strong.mul J).const_mul (4*π^2/N^2)).const_add (1/N^2)
  simp only [mul_zero,add_zero] at K
  apply K.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with lam L
  simp only [gaugeCoeffSq,Function.comp_apply]
  field_simp [M.ne',(sqrt_pos.mpr L).ne',pi_ne_zero];ring

theorem string_coeff_squared{L N:ℝ}(H:0<L)(M:0<N):((bulkDefectCoeff L N)^2) = L/N^2:=by
  unfold bulkDefectCoeff
  rw [div_pow,sq_sqrt H.le]

#print axioms angular_variation
#print axioms physical_shape
#print axioms independent_gauge_limit
end AdS5CFT4.Localization.MixedF1
