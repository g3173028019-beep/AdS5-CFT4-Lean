import AdS5CFT4.Perturbative.GKPCharges
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Uniform short-folded elliptic integrals.
The original nonsingular folded angular chart is retained. Expand its
actual positive inverse square root with a uniform algebraic remainder,
then integrate the true quarter sphere moments. No assumed asymptotic
Taylor series at the fold and no quantum extrapolation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Short
open Real Set MeasureTheory Filter
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false
theorem inv_sqrt_bound {x:ℝ} (X:0≤x):
    0≤1/Real.sqrt (1+x)-1+x/2 ∧
      1/Real.sqrt (1+x)-1+x/2≤3*x^2/8:=by
  let y:=Real.sqrt (1+x)
  have Y:1≤y:=by simpa only [Real.sqrt_one,y] using Real.sqrt_le_sqrt (show (1:ℝ)≤1+x by linarith)
  have P:0<y:=by linarith
  have Q:y^2=1+x:=Real.sq_sqrt (by positivity)
  have D:y+1≠0:=by linarith
  have E:1/y-1+x/2=(y-1)^2*(y+2)/(2*y):=by
    rw [show x=y^2-1 by linarith]
    field_simp [P.ne'] <;>ring
  have F:y-1=x/(y+1):=(eq_div_iff D).2 (by nlinarith only [Q])
  rw [E,F]
  constructor
  · positivity
  · have G:(y+2)/(2*y*(y+1)^2)≤3/8:=by
      apply (div_le_div_iff₀ (by positivity) (by norm_num: (0:ℝ)<8)).mpr
      have A:0≤(y+1)^2-4:=by nlinarith [sq_nonneg (y-1)]
      nlinarith [mul_nonneg P.le A]
    rw [show (x/(y+1))^2*(y+2)/(2*y)=x^2*((y+2)/(2*y*(y+1)^2)) by field_simp [P.ne',D] <;>ring]
    exact (mul_le_mul_of_nonneg_left G (sq_nonneg x)).trans_eq (by ring)
def rem0 (q θ:ℝ):ℝ:=1/c q θ-1+(q*sin θ)^2/2
def rem2 (q θ:ℝ):ℝ:=sin θ^2*rem0 q θ
theorem rem_bounds (q θ:ℝ):
    (0≤rem0 q θ ∧ rem0 q θ≤3*q^4/8)∧
    (0≤rem2 q θ ∧ rem2 q θ≤3*q^4/8):=by
  have A:=inv_sqrt_bound (x:=(q*sin θ)^2) (sq_nonneg _)
  have S:sin θ^2≤1:=by nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (cos θ)]
  have U:sin θ^4≤1:=by nlinarith [mul_le_mul S S (sq_nonneg (sin θ)) zero_le_one]
  have E:3*((q*sin θ)^2)^2/8≤3*q^4/8:=by
    calc
      _=(3*q^4/8)*sin θ^4:=by ring
      _≤(3*q^4/8)*1:=mul_le_mul_of_nonneg_left U (by positivity)
      _=_:=by ring
  change 0≤rem0 q θ ∧ rem0 q θ≤3*((q*sin θ)^2)^2/8 at A
  have B:=A.2.trans E
  refine ⟨⟨A.1,B⟩,mul_nonneg (sq_nonneg _) A.1,?_⟩
  unfold rem2
  calc
    sin θ^2*rem0 q θ≤1*rem0 q θ:=mul_le_mul_of_nonneg_right S A.1
    _≤_:=by simpa using B
theorem rem0_cont (q:ℝ):Continuous (rem0 q):=by
  unfold rem0
  exact ((continuous_const.div (cont_c q) (fun θ=>(c_pos q θ).ne')).sub continuous_const).add
    (((continuous_const.mul Real.continuous_sin).pow 2).div_const _)
theorem rem2_cont (q:ℝ):Continuous (rem2 q):=by unfold rem2;exact (Real.continuous_sin.pow 2).mul (rem0_cont q)
theorem quarter_bound {f:ℝ→ℝ} {D:ℝ} (F:Continuous f) (H:∀x,0≤f x∧f x≤D):
    0≤quarter f∧quarter f≤D*(π/2):=by
  unfold quarter
  constructor
  · exact intervalIntegral.integral_nonneg (by positivity) (fun x _=>(H x).1)
  · have E:=intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=π/2)
      (by positivity) (F.intervalIntegrable _ _) intervalIntegrable_const (fun x _=>(H x).2)
    simpa [mul_comm] using E
theorem sin2_quarter:quarter (fun θ=>sin θ^2)=π/4:=by unfold quarter;rw [integral_sin_sq];simp <;>ring
theorem sin4_quarter:quarter (fun θ=>sin θ^4)=3*π/16:=by
  unfold quarter
  rw [show 4=2+2 by norm_num,integral_sin_pow]
  change _+_*(quarter (fun θ=>sin θ^2))=_
  rw [sin2_quarter]
  simp <;>ring
theorem actual_I0_scaled {q:ℝ} (Q:0<q):I0 q/q=quarter (fun θ=>1/c q θ):=by
  unfold I0 quarter
  rw [←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro θ _
  field_simp [Q.ne',(c_pos q θ).ne']
theorem actual_I2_scaled {q:ℝ} (Q:0<q):I2 q/q^3=quarter (fun θ=>sin θ^2/c q θ):=by
  unfold I2 quarter
  rw [←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro θ _
  unfold r
  field_simp [Q.ne',(c_pos q θ).ne'] <;>ring
theorem rem0_integral (q:ℝ):
    quarter (rem0 q)=quarter (fun θ=>1/c q θ)-(π/2-π*q^2/8):=by
  have A:Continuous (fun θ:ℝ=>1/c q θ):=continuous_const.div (cont_c q) (fun θ=>(c_pos q θ).ne')
  have B:Continuous (fun θ:ℝ=>(q*sin θ)^2/2):=by fun_prop
  have E:(∫ θ in 0..π/2,(q*sin θ)^2/2)=q^2/2*quarter (fun θ=>sin θ^2):=by
    unfold quarter
    simp_rw [mul_pow,div_eq_mul_inv]
    rw [show (fun θ:ℝ=>q^2*sin θ^2*2⁻¹)=(fun θ=> (q^2*2⁻¹)*sin θ^2) by funext θ;ring,intervalIntegral.integral_const_mul]
  have C:Continuous (fun θ:ℝ=>1/c q θ-1):=A.sub continuous_const
  unfold quarter rem0
  rw [intervalIntegral.integral_add (C.intervalIntegrable _ _) (B.intervalIntegrable _ _),
      intervalIntegral.integral_sub (A.intervalIntegrable _ _) intervalIntegrable_const,E,sin2_quarter]
  simp <;>ring
theorem rem2_integral (q:ℝ):
    quarter (rem2 q)=quarter (fun θ=>sin θ^2/c q θ)-(π/4-3*π*q^2/32):=by
  have E:(rem2 q)=(fun θ=>sin θ^2/c q θ-sin θ^2+(q^2/2)*sin θ^4):=by
    funext θ;unfold rem2 rem0;ring
  have A:Continuous (fun θ:ℝ=>sin θ^2/c q θ):=(Real.continuous_sin.pow _).div (cont_c q) (fun θ=>(c_pos q θ).ne')
  have B:Continuous (fun θ:ℝ=>sin θ^2):=by fun_prop
  have C:Continuous (fun θ:ℝ=>(q^2/2)*sin θ^4):=by fun_prop
  rw [E]
  unfold quarter
  have D:Continuous (fun θ:ℝ=>sin θ^2/c q θ-sin θ^2):=A.sub B
  rw [intervalIntegral.integral_add (D.intervalIntegrable _ _) (C.intervalIntegrable _ _),
    intervalIntegral.integral_sub (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  change _-quarter (fun θ=>sin θ^2)+(q^2/2)*quarter (fun θ=>sin θ^4)=_
  rw [sin2_quarter,sin4_quarter]
  ring
theorem actual_I0_error {q:ℝ} (Q:0<q):
    0≤I0 q/q-(π/2-π*q^2/8)∧I0 q/q-(π/2-π*q^2/8)≤3*π*q^4/16:=by
  rw [actual_I0_scaled Q,←rem0_integral]
  have H:=quarter_bound (rem0_cont q) (fun θ=>(rem_bounds q θ).1)
  constructor
  · exact H.1
  · exact H.2.trans_eq (by ring)
theorem actual_I2_error {q:ℝ} (Q:0<q):
    0≤I2 q/q^3-(π/4-3*π*q^2/32)∧I2 q/q^3-(π/4-3*π*q^2/32)≤3*π*q^4/16:=by
  rw [actual_I2_scaled Q,←rem2_integral]
  have H:=quarter_bound (rem2_cont q) (fun θ=>(rem_bounds q θ).2)
  constructor
  · exact H.1
  · exact H.2.trans_eq (by ring)
end AdS5CFT4.Perturbative.GKP.Short
#print axioms AdS5CFT4.Perturbative.GKP.Short.actual_I0_error
#print axioms AdS5CFT4.Perturbative.GKP.Short.actual_I2_error
