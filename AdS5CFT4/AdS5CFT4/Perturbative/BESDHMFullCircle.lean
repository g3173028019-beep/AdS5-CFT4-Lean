import AdS5CFT4.Perturbative.BESDHMHeat

/-! Relate the real half-circle cosine calculation to the literal
unit-circle harmonics exp(i n φ) in the original DHM coefficient.
Actual continuity from the jointly controlled log-Gamma representation
justifies folding each periodic circle and applying its nested integrals. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set
open scoped Interval

def gammaKernel(g ℓ:ℝ)(p:ℝ×ℝ):ℝ:=gammaPhase ℓ (argument g p)

theorem gammaKernel_cont(g ℓ:ℝ):Continuous (gammaKernel g ℓ):=by
  unfold gammaKernel gammaPhase
  apply Continuous.add
  · exact (show Continuous (argument g) by unfold argument;fun_prop).const_mul ℓ
  · apply Continuous.const_mul
    apply MeasureTheory.continuous_of_dominated (bound:=fun t:ℝ=>((4 * |g|)^3/6)*boseMoment 2 t)
    · intro p
      exact (show Measurable (regDensity (argument g p)) by unfold regDensity;fun_prop).aestronglyMeasurable
    · intro p
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      apply (regDensity_bound _ T).trans
      apply mul_le_mul_of_nonneg_right _ (bose_nonneg 2 T)
      gcongr
      exact argument_bound g p
    · exact (bose_L1 2 (by decide)).const_mul _
    · apply ae_of_all;intro t
      unfold regDensity argument
      have C:Continuous (fun p:ℝ×ℝ=>2*g*(cos p.1-cos p.2)*t):=by fun_prop
      exact (C.sub (Real.continuous_sin.comp C)).div_const _

theorem gamma_reflect_left(g ℓ θ φ:ℝ):
    gammaKernel g ℓ (2*π-θ,φ)=gammaKernel g ℓ (θ,φ):=by simp [gammaKernel,argument,cos_two_pi_sub]
theorem gamma_reflect_right(g ℓ θ φ:ℝ):
    gammaKernel g ℓ (θ,2*π-φ)=gammaKernel g ℓ (θ,φ):=by simp [gammaKernel,argument,cos_two_pi_sub]

-- Use the actual source orientation exp(+i n θ).
def circular(n:ℕ)(θ:ℝ):ℂ:=Complex.exp ((((n:ℝ)*θ:ℝ):ℂ)*Complex.I)

theorem circular_reflection(n:ℕ)(θ:ℝ):
    circular n θ+circular n (2*π-θ)=(2*weight n θ:ℝ):=by
  unfold circular weight
  rw [Complex.exp_mul_I,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
    ←Complex.ofReal_cos,←Complex.ofReal_sin]
  rw [show (n:ℝ)*(2*π-θ)=(n:ℝ)*(2*π)-(n:ℝ)*θ by ring,
    cos_nat_mul_two_pi_sub,sin_nat_mul_two_pi_sub]
  push_cast
  ring

def fullCircle(n:ℕ)(f:ℝ→ℂ):ℂ:=
    1/(2*(π:ℂ))*(∫θ in (0:ℝ)..(2*π),circular n θ*f θ)
def halfCircle(n:ℕ)(f:ℝ→ℝ):ℝ:=
    1/π*(∫θ in (0:ℝ)..π,weight n θ*f θ)

theorem actual_circle_fold(n:ℕ)(f:ℝ→ℝ)(C:Continuous f)
    (E:∀θ,f (2*π-θ)=f θ):
    fullCircle n (fun θ=>(f θ:ℂ))=(halfCircle n f:ℂ):=by
  let F:ℝ→ℂ:=fun θ=>circular n θ*(f θ:ℂ)
  have FC:Continuous F:=by
    unfold F circular
    fun_prop
  have R:(∫θ in (0:ℝ)..π,F (2*π-θ))=∫θ in π..(2*π),F θ:=by
    have A:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) F (2*π)
    convert A using 2 <;>ring
  have Csum:(fun θ=>F θ+F (2*π-θ))=fun θ=>((2*weight n θ*f θ:ℝ):ℂ):=by
    funext θ
    change circular n θ*(f θ:ℂ)+circular n (2*π-θ)*(f (2*π-θ):ℂ)=_
    rw [E,←add_mul,circular_reflection]
    push_cast
    ring
  have CI:IntervalIntegrable (fun θ=>F (2*π-θ)) volume 0 π:=
    (FC.comp (by fun_prop)).intervalIntegrable _ _
  unfold fullCircle halfCircle
  change 1/(2*(π:ℂ))*(∫θ in (0:ℝ)..(2*π),F θ)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (FC.intervalIntegrable 0 π) (FC.intervalIntegrable π (2*π)),←R,
    ←intervalIntegral.integral_add (FC.intervalIntegrable 0 π) CI,Csum,
    intervalIntegral.integral_ofReal]
  have W:(fun θ:ℝ=>2*weight n θ*f θ)=fun θ=>2*(weight n θ*f θ):=by funext θ;ring
  rw [W,intervalIntegral.integral_const_mul]
  push_cast
  field_simp

theorem gammaWeighted_L1(n m:ℕ)(g ℓ:ℝ):
    Integrable (fun p=>pairWeight n m p*gammaKernel g ℓ p) anglePair:=by
  have E:(fun p=>pairWeight n m p*gammaKernel g ℓ p)=
      fun p=>ℓ*(pairWeight n m p*argument g p)+2*(∫t,weightedDHM n m g p t ∂timeMeasure):=by
    funext p
    unfold gammaKernel gammaPhase weightedDHM
    rw [integral_const_mul]
    ring
  rw [E]
  exact ((linear_mode_L1 n m g).const_mul ℓ).add
    ((DHM_true_fubini n m g).integral_prod_left.const_mul 2)

def fullDouble(g ℓ:ℝ)(n m:ℕ):ℂ:=
    fullCircle n (fun θ=>fullCircle m (fun φ=>(gammaKernel g ℓ (θ,φ):ℂ)))

theorem actual_double_fold(g ℓ:ℝ)(n m:ℕ):
    fullDouble g ℓ n m=(dhmCoefficient g ℓ n m:ℂ):=by
  let h:ℝ→ℝ:=fun θ=>halfCircle m (fun φ=>gammaKernel g ℓ (θ,φ))
  have A (θ:ℝ):fullCircle m (fun φ=>(gammaKernel g ℓ (θ,φ):ℂ))=(h θ:ℂ):=
    actual_circle_fold m _ ((gammaKernel_cont g ℓ).comp
      (continuous_const.prodMk continuous_id)) (fun φ=>gamma_reflect_right g ℓ θ φ)
  have HC:Continuous h:=by
    unfold h halfCircle
    apply Continuous.const_mul
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ _ _
    have W:Continuous (weight m):=by unfold weight;fun_prop
    exact (W.comp continuous_snd).mul (gammaKernel_cont g ℓ)
  have HR (θ:ℝ):h (2*π-θ)=h θ:=by
    unfold h halfCircle
    simp_rw [gamma_reflect_left g ℓ θ]
  unfold fullDouble
  simp_rw [A]
  rw [actual_circle_fold n h HC HR]
  congr 1
  unfold halfCircle h dhmCoefficient
  have V:(fun θ:ℝ=>weight n θ*(1/π*∫φ in (0:ℝ)..π,weight m φ*gammaKernel g ℓ (θ,φ)))=
      fun θ=>1/π*(∫φ in (0:ℝ)..π,weight n θ*weight m φ*gammaKernel g ℓ (θ,φ)):=by
    funext θ
    rw [show (fun φ=>weight n θ*weight m φ*gammaKernel g ℓ (θ,φ))=
      fun φ=>weight n θ*(weight m φ*gammaKernel g ℓ (θ,φ)) by funext φ;ring,
      intervalIntegral.integral_const_mul]
    ring
  unfold halfCircle
  rw [V,intervalIntegral.integral_const_mul]
  simp_rw [intervalIntegral.integral_of_le pi_pos.le]
  change 1/π*(1/π*(∫θ,∫φ,pairWeight n m (θ,φ)*gammaKernel g ℓ (θ,φ) ∂angleMeasure ∂angleMeasure))=_
  rw [←integral_prod _ (gammaWeighted_L1 n m g ℓ)]
  unfold gammaKernel anglePair
  ring

theorem unit_circle_matches_BES(g ℓ:ℝ)(n m:ℕ):
    (((n:ℝ)+1)*((m:ℝ)+1):ℝ) • fullDouble g ℓ (n+1) (m+1)=
      (allCoefficient g n m:ℂ):=by
  rw [actual_double_fold,Complex.real_smul,←Complex.ofReal_mul,actual_DHM_BES]

#print axioms actual_double_fold
#print axioms unit_circle_matches_BES
end AdS5CFT4.Perturbative.BES
