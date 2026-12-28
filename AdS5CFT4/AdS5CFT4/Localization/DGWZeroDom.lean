import AdS5CFT4.Localization.DGWZeroKernel
import AdS5CFT4.Localization.DGWHeat
/-! # Absolute control needed for the one-dimensional Gaussian Poisson transform
This also treats the uncharged (n=0) term: its signed integral vanishes,
although the positive and negative halves are individually nonempty. -/
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWZeroDom
open DGWLattice DGWZeroKernel

theorem bi : IntegrableOn (fun t : ℝ ↦B₂ t/sqrt t) (Ioi (0:ℝ)) := by
  apply (integrable_inv_one_add_sq.const_mul (96:ℝ)).integrableOn.mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have T := ht.out
  have st := sqrt_pos.2 T
  rw [Real.norm_eq_abs,abs_div,abs_of_pos st,←div_eq_mul_inv]
  by_cases h : t≤1
  · have s : sqrt t≤1 := sqrt_le_one.2 h
    calc
      _ ≤ 48*t/sqrt t := div_le_div_of_nonneg_right (kernel_bound T.le) st.le
      _ = 48*sqrt t := by field_simp [st.ne'];rw [sq_sqrt T.le]
      _ ≤ 48 := by linarith
      _ ≤ 96/(1+t^2) := by apply (le_div_iff₀ (by positivity)).2;have := pow_le_pow_left₀ T.le h 2;nlinarith
  · have h1 := (lt_of_not_ge h).le
    have s : 1≤sqrt t := one_le_sqrt.2 h1
    calc
      _ ≤ |B₂ t| := div_le_self (abs_nonneg _) s
      _ ≤ 48/(1+t)^2 := tail_bound T.le
      _ ≤ 96/(1+t^2) := by apply (div_le_div_iff₀ (by positivity) (by positivity)).2;apply sub_nonneg.mp;ring_nf;positivity

theorem rev (b f : ℝ→ℝ) (inv : ∀t>0,b (1/t)=t*b t) :
    (∫t in Ioi (0:ℝ),b t/sqrt t*f (1/t))=∫t in Ioi (0:ℝ),b t/sqrt t*f t := by
  rw [← integral_comp_rpow_Ioi (fun t : ℝ ↦ b t/sqrt t*f t) (p:=(-1:ℝ)) (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t ht;have T := ht.out
  have s := sqrt_pos.2 T
  norm_num [smul_eq_mul,Real.rpow_neg_one,←one_div]
  rw [inv _ T]
  field_simp [T.ne',s.ne'];rw [sq_sqrt T.le] <;>ring

theorem b_inversion (t : ℝ) (h : 0<t) : B₂ (1/t)=t*B₂ t := by rw [inversion h];field_simp [h.ne']
theorem abs_inv (t : ℝ) (h : 0<t) : |B₂ (1/t)|=t*|B₂ t| := by rw [b_inversion t h,abs_mul,abs_of_pos h]

def plain (y : ℝ) (n : ℤ) (t : ℝ) := B₂ t*exp (-(π/y*n^2)*t)
def dual (y : ℝ) (n : ℤ) (t : ℝ) := B₂ t/sqrt t*exp (-(π*y*n^2)/t)
def direct (y : ℝ) (n : ℤ) (t : ℝ) := B₂ t/sqrt t*exp (-(π*y*n^2)*t)
abbrev posm : Measure ℝ := volume.restrict (Ioi 0)

theorem plain_i {y : ℝ} (hy : 0<y) (n : ℤ) : Integrable (plain y n) posm := by
  by_cases h : n=0
  · subst n;rw [show plain y 0=B₂ by funext t;simp [plain]];exact int_B
  · have n₀ : (n:ℝ)≠0 := by exact_mod_cast h
    exact meas_i (by positivity : 0<π/y*(n:ℝ)^2)

theorem other_i {y : ℝ} (hy : 0<y) (n : ℤ) :
    Integrable (dual y n) posm ∧ Integrable (direct y n) posm := by
  have helper (f : ℝ→ℝ) (m : Measurable f) (b : ∀t>0,0≤f t) :
      Integrable (fun t ↦B₂ t/sqrt t*exp (-f t)) posm := by
    apply bi.norm.mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.2 (neg_nonpos.mpr (b t ht.out)))
  constructor
  · apply (helper (fun t ↦π*y*n^2/t) (by fun_prop) (by intro t ht;positivity)).congr
    filter_upwards with t;unfold dual;rw [neg_div]
  · apply (helper (fun t ↦π*y*n^2*t) (by fun_prop) (by intro t ht;positivity)).congr
    filter_upwards with t;unfold direct;rw [neg_mul]

theorem same {y : ℝ} (hy : 0<y) (n : ℤ) : (∫t,dual y n t ∂posm)=∫t,direct y n t ∂posm := by
  have R := rev B₂ (fun t : ℝ ↦exp (-(π*y*n^2)*t)) b_inversion
  simpa only [dual,direct,mul_one_div] using R

theorem same_norm {y : ℝ} (hy : 0<y) (n : ℤ) : (∫t,‖dual y n t‖ ∂posm)=∫t,‖direct y n t‖ ∂posm := by
  have R := rev (fun t ↦|B₂ t|) (fun t : ℝ ↦exp (-(π*y*n^2)*t)) abs_inv
  simpa only [dual,direct,norm_mul,norm_div,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),abs_of_pos (exp_pos _),mul_one_div] using R

theorem gamma_half {u : ℝ} (h : 0<u) : (∫t in Ioi (0:ℝ),sqrt t*exp (-u*t))=sqrt π/(2*u*sqrt u) := by
  have G := integral_rpow_mul_exp_neg_mul_Ioi (a:=(3/2:ℝ)) (by norm_num) h
  have a : Gamma (3/2)=sqrt π/2 := by rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq];ring
  rw [show (3/2:ℝ)-1=1/2 by norm_num,a,show (3/2:ℝ)=1/2+1 by norm_num,rpow_add (by positivity),rpow_one] at G
  simp_rw [←sqrt_eq_rpow] at G;rw [sqrt_div zero_le_one,sqrt_one] at G
  convert G using 1 <;>first | (apply setIntegral_congr_fun measurableSet_Ioi;intro t _;rw [neg_mul]) | ring

#print axioms same
#print axioms gamma_half
end AdS5CFT4.Localization.DGWZeroDom
