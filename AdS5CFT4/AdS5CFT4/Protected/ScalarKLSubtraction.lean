import AdS5CFT4.Protected.ScalarKLDensity
import AdS5CFT4.Protected.ContactParameters
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Actual finite UV-subtracted CFT spectral Stieltjes transform
at any positive Euclidean momentum squared and any positive
subtraction point. Required number of subtractions: n>Δ−2.
The finite geometric remainder is exact pointwise; integrability
follows from a real Beta integral, not power-counting alone.
No coincident spacetime distribution is chosen. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real Finset
open AdS5CFT4.Protected.Witten.Contact
open scoped BigOperators

def moment(n:ℕ)(d P μ:ℝ):ℝ:=μ^(d-2)/(μ+P)^(n+1)
lemma moment_nonneg(n:ℕ)(d P μ:ℝ)(hP:0<P)(hμ:0≤μ):0≤moment n d P μ:=by unfold moment;positivity
theorem moment_beta(n:ℕ)(d P:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hP:0<P):
    (∫μ:ℝ in Set.Ioi 0,moment n d P μ)=
      P^(d-(n:ℝ)-2)*beta (d-1) ((n:ℝ)+2-d):=by
  have image:(fun t:ℝ=>P*t) '' Set.Ioi 0=Set.Ioi 0:=by
    ext μ;constructor
    · rintro ⟨t,ht,rfl⟩;exact mul_pos hP ht
    · intro h;exact ⟨μ/P,div_pos h hP,mul_div_cancel₀ _ hP.ne'⟩
  have E:=integral_image_eq_integral_abs_deriv_smul (s:=Set.Ioi (0:ℝ)) (f:=fun t:ℝ=>P*t) measurableSet_Ioi
    (fun t _=>((hasDerivAt_id t).const_mul P).hasDerivWithinAt)
    (by intro x hx y hy h;exact (mul_left_cancel₀ hP.ne' h)) (moment n d P)
  rw [image] at E;rw [E,←beta_ray (by linarith:0<d-1) (by linarith:0<(n:ℝ)+2-d),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0:0<t:=ht
  simp only [mul_one,smul_eq_mul]
  change |P| * moment n d P (P*t)=P^(d-(n:ℝ)-2)*ray (d-1) ((n:ℝ)+2-d) t
  unfold moment ray
  rw [abs_of_pos hP,show d-1-1=d-2 by ring,show (d-1)+((n:ℝ)+2-d)=(n:ℝ)+1 by ring,
    Real.mul_rpow hP.le ht0.le,show P*t+P=P*(1+t) by ring,mul_pow,Real.rpow_neg (by positivity:0≤1+t)]
  have A:P^(d-(n:ℝ)-2)*P^((n+1:ℕ):ℝ)=P*P^(d-2):=by
    calc _=P^(d-1):=by rw [←Real.rpow_add hP];congr 1;push_cast;ring
         _=_:=by rw [show d-1=1+(d-2) by ring,Real.rpow_add hP,Real.rpow_one]
  rw [←Real.rpow_natCast P (n+1),←Real.rpow_natCast (1+t) (n+1)]
  push_cast at *
  field_simp [show 0<(1+t)^(↑n+1:ℝ) by positivity,show 0<P^(↑n+1:ℝ) by positivity]
  linear_combination -A
theorem moment_L1(n:ℕ)(d P:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hP:0<P):
    Integrable (moment n d P) posMeasure:=by
  apply Integrable.of_integral_ne_zero
  change (∫ μ:ℝ in Set.Ioi 0,moment n d P μ)≠0
  rw [moment_beta n d P hd hn hP]
  exact (mul_pos (Real.rpow_pos_of_pos hP _) (beta_pos (by linarith) (by linarith))).ne'
def remainder(n:ℕ)(P M μ:ℝ):ℝ:=(-(P-M))^n/((μ+P)*(μ+M)^n)
lemma geometric_remainder(n:ℕ)(P M μ:ℝ)(hP:0<P)(hM:0<M)(hμ:0≤μ):
    1/(μ+P)=(∑j∈range n,(-(P-M))^j/(μ+M)^(j+1))+remainder n P M μ:=by
  have A:μ+P≠0:=by positivity
  have B:μ+M≠0:=by positivity
  induction n with
  |zero=>simp [remainder]
  |succ n ih=>
    rw [sum_range_succ]
    have J:remainder n P M μ=(-(P-M))^n/(μ+M)^(n+1)+remainder (n+1) P M μ:=by
      unfold remainder
      rw [pow_succ (-(P-M)),pow_succ (μ+M)]
      field_simp [A,B] <;>ring
    rw [ih,J,add_assoc]
def subtracted(n:ℕ)(d P M μ:ℝ):ℝ:=density d μ*remainder n P M μ
theorem actual_subtracted_L1(n:ℕ)(d P M:ℝ)(hd:1<d)(hn:d<(n:ℝ)+2)(hP:0<P)(hM:0<M):
    Integrable (subtracted n d P M) posMeasure:=by
  let a:=min P M
  have ha:0<a:=lt_min hP hM
  have V:=((moment_L1 n d a hd hn ha).const_mul (|P-M|^n*rhoFactor d))
  apply V.mono' (by unfold subtracted density rhoFactor remainder;fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Set.Ioi (0:ℝ)) measurableSet_Ioi] with μ hμ
  have hm:0<μ:=hμ
  have F:0<rhoFactor d:=by unfold rhoFactor;have A:0<Real.Gamma d:=Gamma_pos_of_pos (by linarith);have B:0<Real.Gamma (d-1):=Gamma_pos_of_pos (by linarith);positivity
  have A:0<μ+P:=by positivity
  have B:0<μ+M:=by positivity
  have C:0<μ+a:=by positivity
  have H:(μ+a)^(n+1)≤(μ+P)*(μ+M)^n:=by
    rw [pow_succ,mul_comm ((μ+a)^n)]
    exact mul_le_mul (add_le_add_right (min_le_left P M) μ) (pow_le_pow_left₀ C.le (add_le_add_right (min_le_right P M) μ) n) (by positivity) A.le
  unfold subtracted density remainder
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos F,abs_of_nonneg (Real.rpow_nonneg hm.le _),abs_div,abs_pow,abs_neg,
    abs_of_pos (by positivity:(0:ℝ)<(μ+P)*(μ+M)^n)]
  change rhoFactor d*μ^(d-2)*(|P-M|^n/((μ+P)*(μ+M)^n))≤(|P-M|^n*rhoFactor d)*moment n d a μ
  unfold moment
  have T:μ^(d-2)/((μ+P)*(μ+M)^n)≤μ^(d-2)/(μ+a)^(n+1):=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hm.le _) (by positivity) H
  calc _=(|P-M|^n*rhoFactor d)*(μ^(d-2)/((μ+P)*(μ+M)^n)):=by ring
       _≤_:=mul_le_mul_of_nonneg_left T (by positivity)
/-- Sharp UV condition, for a nontrivial change of subtraction
point P≠M. The norm of the remainder dominates a positive
constant times μ^(Δ−n−3) on a genuine large-μ tail. -/
theorem actual_subtracted_not_L1(n:ℕ)(d P M:ℝ)(hd:1<d)(hn:(n:ℝ)+2≤d)(hP:0<P)(hM:0<M)(hPM:P≠M):
    ¬Integrable (subtracted n d P M) posMeasure:=by
  intro I
  let a:=max P M
  have ha:0<a:=lt_of_lt_of_le hP (le_max_left _ _)
  have A:IntegrableOn (subtracted n d P M) (Set.Ioi a):=I.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (le_of_lt ha)) le_rfl)
  let C:=rhoFactor d*|P-M|^n/(2:ℝ)^(n+1)
  have CP:0<C:=by
    have R:0<rhoFactor d:=by unfold rhoFactor;have F:0<Real.Gamma d:=Gamma_pos_of_pos (by linarith);have G:0<Real.Gamma (d-1):=Gamma_pos_of_pos (by linarith);positivity
    have D:0 < |P-M|:=abs_pos.mpr (sub_ne_zero.mpr hPM)
    unfold C;positivity
  have J:IntegrableOn (fun μ:ℝ=>C*μ^(d-(n:ℝ)-3)) (Set.Ioi a):=by
    apply A.norm.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Set.Ioi a) measurableSet_Ioi] with μ hμ
    have hm:0<μ:=lt_trans ha hμ
    have h₁:P≤μ:=le_trans (le_max_left _ _) (le_of_lt hμ)
    have h₂:M≤μ:=le_trans (le_max_right _ _) (le_of_lt hμ)
    have H:(μ+P)*(μ+M)^n≤(2*μ)^(n+1):=by
      rw [pow_succ,mul_comm ((2*μ)^n)]
      apply mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) n) (by positivity) (by positivity)
    have R:0<rhoFactor d:=by have F:0<Real.Gamma d:=Gamma_pos_of_pos (by linarith);have G:0<Real.Gamma (d-1):=Gamma_pos_of_pos (by linarith);unfold rhoFactor;positivity
    unfold subtracted density remainder
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos CP,abs_of_nonneg (Real.rpow_nonneg hm.le _),abs_mul,abs_mul,abs_of_pos R,abs_of_nonneg (Real.rpow_nonneg hm.le _),abs_div,abs_pow,abs_neg,abs_of_pos (by positivity:(0:ℝ)<(μ+P)*(μ+M)^n)]
    have K:C*μ^(d-(n:ℝ)-3)=rhoFactor d*μ^(d-2)*|P-M|^n/(2*μ)^(n+1):=by
      unfold C
      rw [mul_pow]
      have B:μ^(d-(n:ℝ)-3)*μ^((n+1:ℕ):ℝ)=μ^(d-2):=by
        rw [←Real.rpow_add hm];congr 1;push_cast;ring
      rw [←Real.rpow_natCast μ (n+1)]
      field_simp [hm.ne',show 0<μ^((n+1:ℕ):ℝ) by positivity]
      linear_combination B
    rw [K]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) H) (by positivity)
  have D:IntegrableOn (fun μ:ℝ=>μ^(d-(n:ℝ)-3)) (Set.Ioi a):=by
    refine (J.const_mul C⁻¹).congr ?_
    exact Filter.Eventually.of_forall (fun μ=>by change C⁻¹*(C*μ^(d-(n:ℝ)-3))=_;rw [←mul_assoc,inv_mul_cancel₀ CP.ne',one_mul])
  have L: d-(n:ℝ)-3< -1:=(integrableOn_Ioi_rpow_iff ha).mp D
  linarith
#print axioms moment_beta
#print axioms geometric_remainder
#print axioms actual_subtracted_L1
#print axioms actual_subtracted_not_L1
end AdS5CFT4.Protected.ScalarKL
