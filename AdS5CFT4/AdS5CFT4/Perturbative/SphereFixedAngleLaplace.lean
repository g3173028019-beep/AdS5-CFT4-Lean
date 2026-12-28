import AdS5CFT4.Perturbative.SphereFixedAngleBeta

/-! A nonzero neighborhood of the physical positive-Beta saddle gives
the matching lower bound. Together with the global upper bound this
is a rigorous Laplace estimate for the exponential Gamma-ratio rate:
log B(αs,βs)/s → α log α+β log β. Unlike a formal Stirling substitution,
it directly controls the actual measured positive integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FixedAngle
open Real Set MeasureTheory Filter
open scoped Topology ENNReal

theorem beta_lower {α β ε:ℝ}(ha:0<α)(hb:0<β)(hab:α+β=1)(hε:0<ε):
    ∃ C>0,∀ s≥1,C*exp ((s-1)*(entropyRate α β-ε))≤betaMass α β s:=by
  have hα:α∈Ioo (0:ℝ) 1:=⟨ha,by linarith⟩
  let w:=betaD α β 1 α
  have hw:0<w:=betaD_pos α β 1 hα
  obtain ⟨a,ha',A⟩:=Metric.continuousAt_iff.mp (shape_contAt ha hb hab) ε hε
  obtain ⟨b,hb',B⟩:=Metric.continuousAt_iff.mp (betaD_contAt ha hb hab) (w/2) (by positivity)
  let δ:=min (min a b) (min (α/2) (β/2))
  have hd:0<δ:=lt_min (lt_min ha' hb') (lt_min (by positivity) (by positivity))
  have da:δ≤a:=(min_le_left _ _).trans (min_le_left _ _)
  have db:δ≤b:=(min_le_left _ _).trans (min_le_right _ _)
  have dα:δ≤α/2:=(min_le_right _ _).trans (min_le_left _ _)
  have dβ:δ≤β/2:=(min_le_right _ _).trans (min_le_right _ _)
  let I:=Ioo (α-δ) (α+δ)
  have mI:MeasurableSet I:=measurableSet_Ioo
  have subI:I⊆Ioo (0:ℝ) 1:=by
    intro t ht
    change α-δ<t ∧ t<α+δ at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have vI:μ I=ENNReal.ofReal (2*δ):=by
    change volume.restrict (Ioo 0 1) I=_
    rw [Measure.restrict_apply mI,inter_eq_left.mpr subI]
    change volume (Ioo (α-δ) (α+δ))=_
    rw [Real.volume_Ioo]
    congr 1;ring
  have vIreal:μ.real I=2*δ:=by rw [Measure.real,vI,ENNReal.toReal_ofReal (by positivity)]
  refine ⟨(2*δ)*(w/2),by positivity,?_⟩
  intro s hs
  let K:=exp ((s-1)*(entropyRate α β-ε))*(w/2)
  have HC (t:ℝ) (ht:t∈I):K≤betaD α β s t:=by
    have hdist:dist t α<δ:=by
      rw [Real.dist_eq,abs_lt]
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have T:=A (lt_of_lt_of_le hdist da)
    rw [Real.dist_eq,shape_at_saddle hab,abs_lt] at T
    have W:=B (lt_of_lt_of_le hdist db)
    change dist (betaD α β 1 t) w<w/2 at W
    rw [Real.dist_eq,abs_lt] at W
    have W':w/2≤betaD α β 1 t:=by linarith [W.1]
    rw [density_split α β s (subI ht)]
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [T.1]) (sub_nonneg.mpr hs))) W'
      (by positivity) (exp_nonneg _)
  calc
    _=∫t in I,K ∂μ:=by rw [setIntegral_const,vIreal,smul_eq_mul];unfold K;ring
    _≤∫t in I,betaD α β s t ∂μ:=by
      apply setIntegral_mono_on (integrableOn_const (by rw [vI];exact ENNReal.ofReal_ne_top))
        (betaD_integrable ha hb (by linarith)).integrableOn mI HC
    _≤betaMass α β s:=by
      exact setIntegral_le_integral (betaD_integrable ha hb (by linarith))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht=>(betaD_pos α β s ht).le)

/-- Leading logarithmic Stirling rate, here from the true Beta Laplace
integral and both upper and lower bounds. -/
theorem beta_log_rate {α β:ℝ}(ha:0<α)(hb:0<β)(hab:α+β=1):
    Tendsto (fun s:ℝ=>log (betaMass α β s)/s) atTop (𝓝 (entropyRate α β)):=by
  have R(m c:ℝ):Tendsto (fun s:ℝ=>(s-1)*m/s+c/s) atTop (𝓝 m):=by
    have H: Tendsto (fun s:ℝ=>m+(c-m)*s⁻¹) atTop (𝓝 m):=by
      simpa using (tendsto_inv_atTop_zero.const_mul (c-m)).const_add m
    apply H.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    field_simp [show s≠0 by linarith];ring
  apply tendsto_order.2
  constructor
  · intro x hx
    let ε:=(entropyRate α β-x)/2
    have hε:0<ε:=by unfold ε;linarith
    obtain ⟨C,hC,lower⟩:=beta_lower ha hb hab hε
    have M:=R (entropyRate α β-ε) (log C)
    have G:∀ᶠ s:ℝ in atTop,x<(s-1)*(entropyRate α β-ε)/s+log C/s:=
      (tendsto_order.1 M).1 _ (by unfold ε;linarith)
    filter_upwards [G,eventually_ge_atTop (1:ℝ)] with s hg hs
    have hp:0<s:=by linarith
    have F:=Real.log_le_log (mul_pos hC (exp_pos _)) (lower s hs)
    rw [Real.log_mul hC.ne' (exp_pos _).ne',Real.log_exp] at F
    have J: (s-1)*(entropyRate α β-ε)/s+log C/s≤log (betaMass α β s)/s:=by
      rw [←add_div]
      apply (div_le_div_iff_of_pos_right hp).2
      linarith
    exact hg.trans_le J
  · intro x hx
    have M:=R (entropyRate α β) (log (betaMass α β 1))
    have G:∀ᶠ s:ℝ in atTop,(s-1)*entropyRate α β/s+log (betaMass α β 1)/s<x:=
      (tendsto_order.1 M).2 _ hx
    filter_upwards [G,eventually_ge_atTop (1:ℝ)] with s hg hs
    have hp:0<s:=by linarith
    have F:=Real.log_le_log (betaMass_pos ha hb hp) (beta_upper ha hb hab hs)
    rw [Real.log_mul (exp_pos _).ne' (betaMass_pos ha hb zero_lt_one).ne',Real.log_exp] at F
    have J:log (betaMass α β s)/s≤(s-1)*entropyRate α β/s+log (betaMass α β 1)/s:=by
      rw [←add_div]
      exact (div_le_div_iff_of_pos_right hp).2 F
    exact J.trans_lt hg

#print axioms beta_lower
#print axioms beta_log_rate
end AdS5CFT4.Perturbative.FixedAngle
