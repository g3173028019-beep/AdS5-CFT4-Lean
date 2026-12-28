import AdS5CFT4.Perturbative.BESDHMProjection

/-! Dorey–Hofman–Maldacena continuous physical-sheet log-Gamma
kernel: write -i log Γ(1+ia)/Γ(1−ia) as a linear term ℓ*a
plus twice ∫(a t−sin(a t))/(t(exp t−1)) dt. The known
continuous log-Gamma integral representation is explicit input;
the nonzero double-harmonic projection must be independent of ℓ.
The subtracted integrand is absolutely integrable jointly in both
physical circle angles and positive t. In particular we do not
exchange the unregularized sine term with the t integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set Filter

def timeMeasure:Measure ℝ:=volume.restrict (Ioi 0)
instance timeSigma:SigmaFinite timeMeasure:=inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0:ℝ))))
instance pairFinite:IsFiniteMeasure anglePair:=inferInstanceAs (IsFiniteMeasure (angleMeasure.prod angleMeasure))
def regDensity(a t:ℝ):ℝ:=(a*t-sin (a*t))/(t*(exp t-1))
def weightedDHM(n m:ℕ)(g:ℝ)(p:ℝ×ℝ)(t:ℝ):ℝ:=
  pairWeight n m p*regDensity (argument g p) t

theorem regDensity_bound(a:ℝ){t:ℝ}(T:0<t):
    ‖regDensity a t‖≤(|a|^3/6)*boseMoment 2 t:=by
  have P:0<exp t-1:=sub_pos.mpr (one_lt_exp_iff.mpr T)
  unfold regDensity boseMoment
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos T P)]
  calc
    _≤(|a*t|^3/6)/(t*(exp t-1)):=div_le_div_of_nonneg_right (abs_sub_sin_le _) (mul_pos T P).le
    _=_:=by rw [abs_mul,abs_of_pos T];field_simp [T.ne',P.ne'] <;>ring

theorem regDensity_L1(a:ℝ):Integrable (regDensity a) timeMeasure:=by
  apply ((bose_L1 2 (by decide)).const_mul (|a|^3/6)).mono'
  · exact (show Measurable (regDensity a) by unfold regDensity;fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact regDensity_bound a T

theorem argument_bound(g:ℝ)(p:ℝ×ℝ):|argument g p|≤4 * |g|:=by
  unfold argument
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _≤2 * |g| * (|cos p.1|+|cos p.2|):=mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _≤2 * |g| * (1+1):=mul_le_mul_of_nonneg_left (add_le_add (abs_cos_le_one _) (abs_cos_le_one _)) (by positivity)
    _=_:=by ring

theorem pairWeight_bound(n m:ℕ)(p:ℝ×ℝ):|pairWeight n m p|≤1:=by
  unfold pairWeight weight
  rw [abs_mul]
  exact (mul_le_mul (abs_cos_le_one _) (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem joint_bound(n m:ℕ)(g:ℝ)(p:ℝ×ℝ){t:ℝ}(T:0<t):
    ‖weightedDHM n m g p t‖≤((4 * |g|)^3/6)*boseMoment 2 t:=by
  rw [weightedDHM,Real.norm_eq_abs,abs_mul]
  calc
    _≤1*(|argument g p|^3/6*boseMoment 2 t):=mul_le_mul
      (pairWeight_bound n m p) (regDensity_bound (argument g p) T) (abs_nonneg _) zero_le_one
    _≤_:=by
      rw [one_mul]
      apply mul_le_mul_of_nonneg_right _ (bose_nonneg 2 T)
      gcongr
      exact argument_bound g p

theorem joint_measurable(n m:ℕ)(g:ℝ):
    Measurable (fun q:(ℝ×ℝ)×ℝ=>weightedDHM n m g q.1 q.2):=by
  unfold weightedDHM regDensity pairWeight argument weight
  fun_prop

theorem DHM_true_fubini(n m:ℕ)(g:ℝ):
    Integrable (fun q:(ℝ×ℝ)×ℝ=>weightedDHM n m g q.1 q.2) (anglePair.prod timeMeasure):=by
  have B:Integrable (fun t:ℝ=>((4 * |g|)^3/6)*boseMoment 2 t) timeMeasure:=
    (bose_L1 2 (by decide)).const_mul _
  apply (B.comp_snd anglePair).mono' (joint_measurable n m g).aestronglyMeasurable
  have T:∀ᵐ q:(ℝ×ℝ)×ℝ ∂anglePair.prod timeMeasure,0<q.2:=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [T] with q Q
  exact joint_bound n m g q.1 Q

theorem heat_projection(n m:ℕ)(N:0<n)(M:0<m)(g t:ℝ):
    (∫p,weightedDHM n m g p t ∂anglePair)=
      -(π^2*sin (π*((n:ℝ)-m)/2))*
        (allJ n (g*t)*allJ m (g*t)/(t*(exp t-1))):=by
  have E:(fun p=>weightedDHM n m g p t)=
      fun p=>(t*(pairWeight n m p*argument g p)-pairWeight n m p*sin (argument g p*t))/(t*(exp t-1)):=by
    funext p;unfold weightedDHM regDensity
    ring
  rw [E,integral_div,integral_sub ((linear_mode_L1 n m g).const_mul t)
    (sine_mode_L1 n m g t),integral_const_mul,linear_mode_zero n m N M g,
    mul_zero,zero_sub,sine_projection]
  ring

def gammaPhase(ℓ a:ℝ):ℝ:=ℓ*a+2*∫t,regDensity a t ∂timeMeasure
def dhmCoefficient(g ℓ:ℝ)(n m:ℕ):ℝ:=
  1/π^2*∫p,pairWeight n m p*gammaPhase ℓ (argument g p) ∂anglePair

/-- This is the actual phase projection of the continuous branch of
-i log Γ ratio; since the review writes i log Γ in its coefficients,
there is a minus sign in translating to its c_(r,s). Existing BES
charges have the extra i/r normalization, so the physical
coefficient is instead n*m times this phase projection. -/
theorem physical_dhm_coefficient(g ℓ:ℝ)(n m:ℕ)(N:0<n)(M:0<m):
    dhmCoefficient g ℓ n m=
      -(2*sin (π*((n:ℝ)-m)/2))*
      (∫t,allJ n (g*t)*allJ m (g*t)/(t*(exp t-1)) ∂timeMeasure):=by
  have E:(fun p=>pairWeight n m p*gammaPhase ℓ (argument g p))=
      fun p=>ℓ*(pairWeight n m p*argument g p)+2*(∫t,weightedDHM n m g p t ∂timeMeasure):=by
    funext p
    unfold gammaPhase weightedDHM
    rw [integral_const_mul]
    ring
  rw [dhmCoefficient,E,integral_add ((linear_mode_L1 n m g).const_mul ℓ)
      ((DHM_true_fubini n m g).integral_prod_left.const_mul 2),
    integral_const_mul,linear_mode_zero n m N M g,mul_zero,zero_add,integral_const_mul,
    integral_integral_swap (DHM_true_fubini n m g)]
  simp_rw [heat_projection n m N M g]
  rw [integral_const_mul]
  field_simp

theorem actual_DHM_BES(g ℓ:ℝ)(n m:ℕ):
    ((n:ℝ)+1)*((m:ℝ)+1)*dhmCoefficient g ℓ (n+1) (m+1)=allCoefficient g n m:=by
  rw [physical_dhm_coefficient g ℓ (n+1) (m+1) (by omega) (by omega)]
  unfold allCoefficient allKernel timeMeasure
  push_cast
  have E:sin (π*((n:ℝ)+1-((m:ℝ)+1))/2)=
      -cos (π*((m:ℝ)-n-1)/2):=by
    rw [show π*((n:ℝ)+1-((m:ℝ)+1))/2=-(π*((m:ℝ)-n)/2) by ring,
      sin_neg,show π*((m:ℝ)-n-1)/2=π*((m:ℝ)-n)/2-π/2 by ring,cos_sub]
    simp [cos_pi_div_two,sin_pi_div_two]
  rw [E]
  ring

#print axioms DHM_true_fubini
#print axioms actual_DHM_BES
end AdS5CFT4.Perturbative.BES
