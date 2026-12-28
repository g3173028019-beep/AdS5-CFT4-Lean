import AdS5CFT4.Localization.DefectBootstrapSimplePole
/-! Exact actual mode integral for the residue of K₂ at Δ=1. The
hypergeometric coefficients are not selected low terms: the closed
rational form is proved for every n and the exchange is through L¹. -/
noncomputable section
open Real Filter Set MeasureTheory Polynomial Finset
open scoped Topology
namespace AdS5CFT4.Localization.DefectBootstrap

local instance : IsFiniteMeasure μ:=⟨half_finite⟩

lemma actual_hc_threshold_step(n:ℕ):
    ((n:ℝ)+1)*(6+n)*hc 1 (n+1)=(2+n)*(3+n)*hc 1 n:=by
  have P:0<(ascPochhammer ℝ n).eval (6:ℝ):=ascPochhammer_pos _ _ (by norm_num)
  have E:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have U:(n:ℝ)+1≠0:=by positivity
  have V:6+(n:ℝ)≠0:=by positivity
  unfold hc ordinaryHypergeometricCoefficient
  norm_num
  rw [ascPochhammer_succ_eval,ascPochhammer_succ_eval,ascPochhammer_succ_eval,Nat.factorial_succ]
  push_cast
  field_simp [P.ne',E,U,V] <;>ring

lemma threshold_hc(n:ℕ):
    hc 1 n=60*((n:ℝ)+1)/(((n:ℝ)+3)*(n+4)*(n+5)):=by
  induction n with
  |zero=>norm_num [coeff_zero]
  |succ n ih=>
    have S:=actual_hc_threshold_step n
    rw [ih] at S
    push_cast
    have P:0<(n:ℝ)+1:=by positivity
    have Q:0<(n:ℝ)+6:=by positivity
    have E:((n:ℝ)+1)*(6+n)≠0:=by positivity
    apply (mul_left_cancel₀ E)
    rw [S]
    field_simp <;>ring

lemma half_monomial(n:ℕ):
    (∫x,x^n ∂μ)=(1/2:ℝ)^(n+1)/(n+1):=by
  change (∫x in half,x^n)=_
  unfold half
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2),integral_pow]
  simp

def residueMode(n:ℕ)(x:ℝ):ℝ:=hc 1 n*((1-2*x)*x^n)
def modeMass(n:ℕ):ℝ:=60*(1/2:ℝ)^(n+1)/(((n:ℝ)+2)*(n+3)*(n+4)*(n+5))

lemma monomial_int(n:ℕ):Integrable (fun x:ℝ=>x^n) μ:=by
  apply Integrable.mono' (integrable_const (1:ℝ)) (continuous_id.pow n).aestronglyMeasurable
  filter_upwards [ae_restrict_mem half_measurable] with x X
  change ‖x^n‖≤1
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg X.1.le _)]
  exact pow_le_one₀ X.1.le (by linarith [X.2])

lemma residue_mode_int(n:ℕ):Integrable (residueMode n) μ:=by
  have E:residueMode n=(fun x:ℝ=>hc 1 n*(x^n-2*x^(n+1))):=by
    funext x
    unfold residueMode
    rw [pow_succ]
    ring
  rw [E]
  exact ((monomial_int n).sub ((monomial_int (n+1)).const_mul 2)).const_mul _

lemma residue_mode_pos(n:ℕ){x:ℝ}(X:x∈half):0≤residueMode n x:=by
  unfold residueMode
  rw [threshold_hc]
  have A:0≤1-2*x:=by linarith [X.2]
  exact mul_nonneg (by positivity) (mul_nonneg A (pow_nonneg X.1.le _))

lemma mode_integral(n:ℕ):
    (∫x,residueMode n x ∂μ)=modeMass n:=by
  have E:residueMode n=(fun x:ℝ=>hc 1 n*(x^n-2*x^(n+1))):=by
    funext x
    unfold residueMode
    rw [pow_succ]
    ring
  rw [E,integral_const_mul,integral_sub (monomial_int n) ((monomial_int (n+1)).const_mul 2),integral_const_mul,
    half_monomial,half_monomial,threshold_hc,modeMass,pow_succ (1/2:ℝ) (n+1)]
  push_cast
  field_simp <;>ring

lemma mode_mass_summable:Summable modeMass:=by
  apply Summable.of_nonneg_of_le (f:=fun n:ℕ=>60*(1/2:ℝ)^(n+1))
  · intro n;unfold modeMass;positivity
  · intro n;unfold modeMass
    apply div_le_self (by positivity)
    have N:0≤(n:ℝ):=Nat.cast_nonneg n
    nlinarith [pow_nonneg N 2,pow_nonneg N 3,pow_nonneg N 4]
  · have H:=summable_geometric_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num)
    exact ((summable_nat_add_iff 1).2 H).mul_left 60

lemma actual_mode_norm(n:ℕ):(∫x,‖residueMode n x‖ ∂μ)=modeMass n:=by
  rw [←mode_integral n]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem half_measurable] with x X
  rw [Real.norm_eq_abs,abs_of_nonneg (residue_mode_pos n X)]

theorem actual_residue_series:simpleResidue=∑'n,modeMass n:=by
  have E:∀x,(1-2*x)*H 1 x=∑'n,residueMode n x:=by
    intro x
    rw [H_eq_tsum,←tsum_mul_left]
    apply tsum_congr
    intro n
    unfold residueMode
    ring
  have N:Summable (fun n:ℕ=>∫x,‖residueMode n x‖ ∂μ):=by
    simpa only [actual_mode_norm] using mode_mass_summable
  unfold simpleResidue
  simp_rw [E]
  rw [←integral_tsum_of_summable_integral_norm residue_mode_int N]
  simp_rw [mode_integral]

lemma actual_residue_positive:0<simpleResidue:=by
  rw [actual_residue_series]
  have B:modeMass 0≤∑'n,modeMass n:=mode_mass_summable.le_tsum 0 (fun n _=>by unfold modeMass;positivity)
  apply lt_of_lt_of_le ?_ B
  norm_num [modeMass]

#print axioms actual_residue_series
#print axioms actual_residue_positive
end AdS5CFT4.Localization.DefectBootstrap
