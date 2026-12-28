import AdS5CFT4.Localization.AnnulusCutoff

/-! # Renormalized Routhian for the actual Gross--Ooguri rotational annulus
Subtract the physical conserved log-radius momentum from the actual
UV-subtracted half area. The residual and endpoint momentum are
regularized algebraically before differentiation. -/
namespace AdS5CFT4.Localization.AnnulusRouthian
open Real Set MeasureTheory AnnulusSaddle AnnulusLimits
noncomputable section

def C (s u:ℝ) := 1+(1-s^2)*u^2
def G (s u:ℝ) := sqrt (B s u)/(s*u^2*sqrt (A s u))
def Q (s u:ℝ) := sqrt (B s u)/(s^2*u*sqrt (A s u))
def R (s u:ℝ) := -(1-s^2)*u^2/(s*sqrt (A s u)*(sqrt (A s u)+sqrt (B s u)))
def J (s u:ℝ) := u/s*R s u
def legendre (s:ℝ) := halfArea s-kappa s*halfSpan s

theorem Cpos {s u:ℝ} (S:s∈Icc (0:ℝ) 1) : 0<C s u := by
  have h : 0≤1-s^2:=by nlinarith [mul_nonneg S.1 (sub_nonneg.mpr S.2)]
  unfold C;positivity

theorem factor_B (s u:ℝ) : B s u=(1-u^2)*C s u := rfl

theorem sqrt_B_factor {s u:ℝ} (S:s∈Icc (0:ℝ) 1) (U:u∈Icc (0:ℝ) 1) :
    sqrt (B s u)=sqrt (1-u^2)*sqrt (C s u) := by
  rw [factor_B,Real.sqrt_mul (by nlinarith [mul_nonneg U.1 (sub_nonneg.mpr U.2)])]

theorem G_legendre {s u:ℝ} (S:s∈Ioo (0:ℝ) 1) (U:u∈Ioo (0:ℝ) 1) :
    area s u-kappa s*yvel s u=G s u := by
  have PA:=A_closed (Ioo_subset_Icc_self S) U
  have PB:=B_closed (Ioo_subset_Icc_self S) U
  have H:0≤1-s^2:=by nlinarith [mul_nonneg S.1.le (sub_nonneg.mpr S.2.le)]
  unfold area kappa yvel G
  field_simp [S.1.ne',U.1.ne',(sqrt_pos.2 PA).ne',(sqrt_pos.2 PB).ne']
  rw [sq_sqrt H]
  rw [sq_sqrt PA.le,sq_sqrt PB.le]
  linarith [identity s u]

theorem R_exact {s u:ℝ} (S:s∈Ioo (0:ℝ) 1) (U:u∈Ioo (0:ℝ) 1) :
    R s u=G s u-1/(s*u^2) := by
  have PA:=A_closed (Ioo_subset_Icc_self S) U
  have PB:=B_closed (Ioo_subset_Icc_self S) U
  have H:(sqrt (A s u)-sqrt (B s u))*(sqrt (A s u)+sqrt (B s u))=(1-s^2)*u^4:=by
    rw [show (sqrt (A s u)-sqrt (B s u))*(sqrt (A s u)+sqrt (B s u))=
       (sqrt (A s u))^2-(sqrt (B s u))^2 by ring,sq_sqrt PA.le,sq_sqrt PB.le]
    linarith [identity s u]
  unfold R G
  field_simp [S.1.ne',U.1.ne',(sqrt_pos.2 PA).ne',(add_pos (sqrt_pos.2 PA) (sqrt_pos.2 PB)).ne']
  linear_combination H

theorem J_exact {s u:ℝ} (S:s∈Ioo (0:ℝ) 1) (U:u∈Ioo (0:ℝ) 1) :
    J s u=Q s u-1/(s^2*u) := by
  unfold J Q
  rw [R_exact S U]
  unfold G
  field_simp [S.1.ne',U.1.ne',(sqrt_pos.2 (A_closed (Ioo_subset_Icc_self S) U)).ne']

theorem R_bind {s u:ℝ} (S:s∈Ioo (0:ℝ) 1) (U:u∈Ioo (0:ℝ) 1) :
    R s u=residual s u/s-kappa s*yvel s u := by
  rw [R_exact S U,←G_legendre S U,←AnnulusCutoff.residual_identity S U]
  field_simp [S.1.ne',U.1.ne']
  ring

theorem R_cont_u {s:ℝ} (S:s∈Ioo (0:ℝ) 1) : ContinuousOn (R s) (Icc (0:ℝ) 1) := by
  intro u hu
  have PA:=sqrt_pos.2 (Apos S hu)
  unfold R A B
  fun_prop (disch:=exact mul_ne_zero (mul_ne_zero S.1.ne' PA.ne') (add_pos_of_pos_of_nonneg PA (sqrt_nonneg _)).ne')

theorem J_cont_u {s:ℝ} (S:s∈Ioo (0:ℝ) 1) : ContinuousOn (J s) (Icc (0:ℝ) 1) :=
  (continuous_id.continuousOn.div continuousOn_const (fun _ _=>S.1.ne')).mul (R_cont_u S)

theorem J_ends {s:ℝ} (S:s∈Ioo (0:ℝ) 1) : J s 0=0 ∧ J s 1= -1/s^2 := by
  constructor
  · simp [J]
  · have PA:0<1-s^2:=sub_pos.mpr (pow_lt_one₀ S.1.le S.2 (by decide))
    unfold J R A B
    simp only [one_pow,mul_one,sub_self,zero_mul,Real.sqrt_zero,add_zero]
    field_simp [S.1.ne',(sqrt_pos.2 PA).ne']
    rw [sq_sqrt PA.le]

theorem R_i {s:ℝ} (S:s∈Ioo (0:ℝ) 1) : Integrable (R s) m := by
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    ((R_cont_u S).intervalIntegrable_of_Icc zero_le_one))

theorem legendre_exact {s:ℝ} (S:s∈Ioo (0:ℝ) 1) :
    legendre s=(∫u in Ioo (0:ℝ) 1,R s u)-1/s := by
  unfold legendre halfArea ren
  rw [setIntegral_congr_fun measurableSet_Ioo (fun u U=>R_bind S U),span_chart]
  rw [integral_sub ((residual_i (Ioo_subset_Icc_self S)).div_const _) ((y_i (Ioo_subset_Icc_self S)).const_mul _)]
  rw [integral_div,integral_const_mul]
  ring

#print axioms legendre_exact
#print axioms J_ends
end
end AdS5CFT4.Localization.AnnulusRouthian
