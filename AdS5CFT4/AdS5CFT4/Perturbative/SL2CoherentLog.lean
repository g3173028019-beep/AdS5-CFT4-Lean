import AdS5CFT4.Perturbative.SL2CoherentEdge
/-! # Summing the actual noncompact coherent graph

The summability and norm of the true occupation-space edge form were
verified separately. Apply the convergent complex Taylor logarithm
inside |t q|<1 to evaluate the remaining separation sum. The log is
therefore a computed expectation, not an imposed classical energy.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2Coherent
open Complex

private theorem phase_norm (q : ℂ) (hq : normSq q=1) (d : ℕ) :
    normSq (q^d)=1 := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ,normSq_mul,ih,hq,mul_one]

private theorem sep_expand (t : ℝ) (q : ℂ) (hq : normSq q=1) (d : ℕ) :
    sepTerm t q d=2*(t^(d+1)/(d+1)-(((t:ℂ)*q)^(d+1)).re/(d+1)) := by
  -- Use a direct real-part expansion of the squared amplitude.
  have H:=phase_norm q hq (d+1)
  have E : normSq (1-q^(d+1))=2-2*(q^(d+1)).re := by
    simp only [normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im] at H ⊢
    nlinarith
  unfold sepTerm
  rw [E,mul_pow,Complex.mul_re,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem actual_log_norm (t : ℝ) (ht : 0≤t) (h1 : t<1) (q : ℂ) (hq : normSq q=1) :
    bondForm t q=2*(Real.log ‖1-(t:ℂ)*q‖-Real.log (1-t)) := by
  have hqn : ‖q‖=1 := by rw [normSq_eq_norm_sq] at hq;nlinarith [norm_nonneg q]
  have ht' : ‖(t:ℂ)‖<1 := by simpa [Complex.norm_of_nonneg ht,abs_of_nonneg ht] using h1
  have hz : ‖(t:ℂ)*q‖<1 := by simpa [norm_mul,hqn,Complex.norm_of_nonneg ht,abs_of_nonneg ht] using h1
  have A:=Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' ht')
  have B:=Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hz)
  have C:=((A.sub B).mul_left 2)
  have Z : (fun d : ℕ=>2*(((t:ℂ)^(d+1)/(d+1)).re-
      (((t:ℂ)*q)^(d+1)/(d+1)).re))=sepTerm t q := by
    funext d
    rw [sep_expand t q hq]
    have E : (((t:ℂ)^ (d+1)/(d+1))).re=t^(d+1)/(d+1) := by
      push_cast
      norm_num [Complex.div_re,Complex.normSq_apply]
      field_simp
      rw [←Complex.ofReal_pow,Complex.ofReal_re]
    have F : ((((t:ℂ)*q)^(d+1)/(d+1))).re=
      (((t:ℂ)*q)^(d+1)).re/(d+1) := by
      rw [show ((d:ℂ)+1)=((d+1:ℝ):ℂ) by push_cast;rfl,Complex.div_ofReal_re]
    rw [E,F]
  rw [Z] at C
  rw [(actual_coherent_form t ht h1 q hq).2,C.tsum_eq]
  simp only [Complex.neg_re,Complex.log_re]
  have E : ‖1-(t:ℂ)‖=1-t := by
    rw [show 1-(t:ℂ)=((1-t:ℝ):ℂ) by push_cast;ring,Complex.norm_of_nonneg (by linarith)]
  rw [E]
  ring

theorem actual_log_ratio (t : ℝ) (ht : 0≤t) (h1 : t<1) (q : ℂ) (hq : normSq q=1) :
    bondForm t q=Real.log (normSq (1-(t:ℂ)*q)/(1-t)^2) := by
  have hqn : ‖q‖=1 := by rw [normSq_eq_norm_sq] at hq;nlinarith [norm_nonneg q]
  have hz : 1-(t:ℂ)*q≠0 := by
    intro e
    have E : ‖(t:ℂ)*q‖=1 := by rw [←sub_eq_zero.mp e,norm_one]
    rw [norm_mul,hqn,Complex.norm_of_nonneg ht,mul_one] at E
    linarith
  rw [actual_log_norm t ht h1 q hq,normSq_eq_norm_sq,
    Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)) (pow_ne_zero _ (by linarith:1-t≠0)),
    Real.log_pow,Real.log_pow]
  ring

def phase (θ : ℝ) : ℂ := Complex.exp (θ*Complex.I)

theorem phase_sq (θ : ℝ) : normSq (phase θ)=1 := by
  rw [normSq_eq_norm_sq,phase,Complex.norm_exp]
  simp [Complex.mul_re]

theorem circle_norm (t θ : ℝ) :
    normSq (1-(t:ℂ)*phase θ)=(1-t)^2+4*t*Real.sin (θ/2)^2 := by
  have H:=phase_sq θ
  have E : (phase θ).re=Real.cos θ := by simp [phase,Complex.exp_ofReal_mul_I_re]
  simp only [normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add] at H ⊢
  have E2 : (phase θ).re=1-2*Real.sin (θ/2)^2 := by
    rw [E]
    rw [show θ=2*(θ/2) by ring,Real.cos_two_mul_eq_one_sub]
    ring
  nlinarith [congrArg (fun a : ℝ=>t^2*a) H,congrArg (fun a : ℝ=>t*a) E2]

/-- Fixed mean derivative density u=t/(1−t). Equal-radius adjacent
coherent directions differing by θ have the measured logarithmic bond. -/
theorem actual_circular_bond (u θ : ℝ) (hu : 0≤u) :
    bondForm (u/(1+u)) (phase θ)=Real.log (1+4*u*(1+u)*Real.sin (θ/2)^2) := by
  have h : 0<1+u := by positivity
  have ht : 0≤u/(1+u) := by positivity
  have h1 : u/(1+u)<1 := (div_lt_one h).mpr (by linarith)
  rw [actual_log_ratio _ ht h1 _ (phase_sq θ),circle_norm]
  congr 1
  rw [show 1-u/(1+u)=1/(1+u) by field_simp;ring]
  field_simp [h.ne'] <;> ring

#print axioms actual_log_norm
#print axioms actual_circular_bond
end AdS5CFT4.Perturbative.SL2Coherent
