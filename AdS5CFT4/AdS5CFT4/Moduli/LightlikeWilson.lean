import AdS5CFT4.Moduli.LightlikeCalibration
/-! Genuine horizon-reaching embedding, straight-string subtraction and
small-transverse-width Wilson exponent. The adjoint double is the explicit
planar factorization input; no choice among inequivalent real-time contours
follows just from the classical area equation. -/
noncomputable section
namespace AdS5CFT4.Moduli.Lightlike
open Real Set Filter MeasureTheory Black
open scoped Topology Interval
def transverseDisplacement(L H ℓ t:ℝ):ℝ:=∫s in (0:ℝ)..t,minimizingSlope L H ℓ s
theorem endpoints {L H:ℝ}(hL:0<L)(hH:0<H)(ℓ:ℝ):
    transverseDisplacement L H ℓ 0=0 ∧ transverseDisplacement L H ℓ 1=ℓ/2:=by
  have eq:=(minimizing_physical hL hH ℓ).2.1
  constructor
  · simp [transverseDisplacement]
  · rw [transverseDisplacement,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo];unfold span at eq;linarith
theorem embedding_tangent {L H t:ℝ}(hL:0<L)(hH:0<H)(ht:t∈Ioo (0:ℝ) 1)(ℓ:ℝ):
    HasDerivAt (transverseDisplacement L H ℓ) (minimizingSlope L H ℓ t) t:=by
  have int:IntervalIntegrable (minimizingSlope L H ℓ) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (minimizing_physical hL hH ℓ).1.1
  apply intervalIntegral.integral_hasDerivAt_right (int.mono_set (by
    rw [uIcc_of_le ht.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc le_rfl ht.2.le))
  · apply StronglyMeasurable.stronglyMeasurableAtFilter;apply Measurable.stronglyMeasurable;unfold minimizingSlope opticalWeight inverseRoot;fun_prop
  · unfold minimizingSlope opticalWeight inverseRoot
    have sq:0<sqrt (1-t^4):=sqrt_pos.mpr (AdS5CFT4.Localization.VacuumStripMath.turnPositive ht)
    fun_prop (disch:=exact sq.ne')
def fundamental(T L H:ℝ)(p q:ℝ→ℝ):ℝ:=T*prefactor L H*(arc p (opticalWeight L H)+arc q (opticalWeight L H))
def connected(T L H ℓ:ℝ):ℝ:=fundamental T L H (minimizingSlope L H ℓ) (minimizingSlope L H ℓ)
def straight(T L H:ℝ):ℝ:=fundamental T L H (fun _=>0) (fun _=>0)
def planarAdjoint(T L H ℓ:ℝ):ℝ:=2*(connected T L H ℓ-straight T L H)
theorem exact_subtraction {L H:ℝ}(hL:0<L)(hH:0<H)(T ℓ:ℝ):
    planarAdjoint T L H ℓ=2*T*prefactor L H*(dist2 ℓ (height L H)-2*height L H):=by
  have w0:arc (fun _=>0) (opticalWeight L H)=height L H:=by
    rw [←wspan L H];unfold arc span
    apply setIntegral_congr_fun measurableSet_Ioo;intro t _
    simp only [zero_pow (by decide:2≠0),zero_add];exact sqrt_sq (by unfold opticalWeight inverseRoot;positivity)
  have co:=(minimizing_physical hL hH ℓ).2.2
  unfold planarAdjoint connected straight fundamental;rw [w0,←co];ring
theorem same_exterior_shorter {L H:ℝ}(hL:0<L)(hH:0<H)(ℓ:ℝ):
    |ℓ|<dist2 ℓ (height L H):=by
  have a:0<height L H:=by unfold height;positivity [optical_pos]
  rw [dist2,lt_sqrt (abs_nonneg _)];rw [sq_abs];nlinarith [sq_pos_of_pos a]
def qhat (T L H:ℝ):ℝ:=4*sqrt 2*limUnder (𝓝[>] (0:ℝ)) (fun ℓ=>planarAdjoint T L H ℓ/ℓ^2)
theorem width_limit {L H:ℝ}(hL:0<L)(hH:0<H)(T:ℝ):
    Tendsto (fun ℓ=>planarAdjoint T L H ℓ/ℓ^2) (𝓝[>] (0:ℝ)) (𝓝 (T*prefactor L H/(2*height L H))):=by
  let A:=height L H; have ap:0<A:=by dsimp [A,height];positivity [optical_pos]
  have dc:Continuous (fun ℓ=>dist2 ℓ A):=by unfold dist2;fun_prop
  have d0:dist2 0 A=2*A:=by simp [dist2,sqrt_sq (by positivity:0≤2*A)]
  have te:=(tendsto_const_nhds (x:=2*T*prefactor L H)).div ((dc.tendsto 0).add_const (2*A)) (by rw [d0];positivity)
  have tgt:2*T*prefactor L H/(dist2 0 A+2*A)=T*prefactor L H/(2*A):=by rw [d0];ring
  rw [←tgt];apply (te.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  have lp:0<ℓ:=hℓ;have den:0<dist2 ℓ A+2*A:=by unfold dist2;positivity
  rw [exact_subtraction hL hH];change 2*T*prefactor L H/(dist2 ℓ A+2*A)=2*T*prefactor L H*(dist2 ℓ A-2*A)/ℓ^2
  field_simp [lp.ne',den.ne'];have s:(dist2 ℓ A)^2=ℓ^2+(2*A)^2:=sq_sqrt (by positivity)
  linear_combination (norm:=ring_nf) -(T*prefactor L H)*s
theorem qhat_value {L H:ℝ}(hL:0<L)(hH:0<H)(T:ℝ):qhat T L H=2*T*H^3/(L^4*opticalI):=by
  rw [qhat,(width_limit hL hH T).limUnder_eq,prefactor,height];field_simp [hL.ne',hH.ne',optical_pos.ne',(sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne'] <;>ring
theorem qhat_D3 {gs α L r H:ℝ}{N:ℕ}(hg:0<gs)(hr:0<r)(hα:0<α)(hL:0<L)(hH:0<H)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N):
    qhat (stringTension α) L H=Real.pi*sqrt Real.pi*Gamma (3/4)/Gamma (5/4)*
      sqrt (4*Real.pi*gs*N)*(hawkingT L H)^3:=by
  have s:=RetardedString.string_coefficient hg hr hα hL flux
  rw [qhat_value hL hH,optical_gamma,hawkingT,show sqrt (4*Real.pi*gs*N)=(stringTension α*L^2)*(2*Real.pi) by rw [s];field_simp]
  field_simp [hL.ne',Real.pi_ne_zero,(sqrt_pos_of_pos Real.pi_pos).ne',
    (Gamma_pos_of_pos (by norm_num:0<(3/4:ℝ))).ne',(Gamma_pos_of_pos (by norm_num:0<(5/4:ℝ))).ne']
  rw [sq_sqrt Real.pi_pos.le] <;> ring
#print axioms embedding_tangent
#print axioms exact_subtraction
#print axioms qhat_D3
end AdS5CFT4.Moduli.Lightlike
