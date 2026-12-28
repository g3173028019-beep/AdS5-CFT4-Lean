import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Ring.GeomSum
/-! # Uniform finite-geometric BMN double-scaling limit, including resonance.
The phase sum is the literal finite exponential sum divided by L+1.
At a nonzero limiting frequency evaluate the genuine geometric polynomial;
at exact resonance use a uniform small-exponential estimate instead of
dividing by a vanishing frequency. This is independent of color or Wick data. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN.GeometricLimit
open Complex Filter Finset
open scoped Topology
theorem scaled_exp {u t:ℕ→ℂ} {a:ℂ}
    (T:Tendsto t atTop (𝓝 0)) (A:Tendsto (fun n=>u n*t n) atTop (𝓝 a)):
    Tendsto (fun n=>u n*(Complex.exp (t n)-1)) atTop (𝓝 a):=by
  have E:Tendsto (fun n=>u n*(Complex.exp (t n)-1-t n)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have B: Tendsto (fun n=>‖u n*t n‖*‖t n‖) atTop (𝓝 0):=by
      simpa only [norm_zero,mul_zero] using A.norm.mul T.norm
    apply squeeze_zero' (Eventually.of_forall fun n=>norm_nonneg _) _ B
    filter_upwards [T.norm.eventually (eventually_lt_nhds (by norm_num:‖(0:ℂ)‖<(1:ℝ)))] with n N
    calc
      ‖u n*(Complex.exp (t n)-1-t n)‖=‖u n‖*‖Complex.exp (t n)-1-t n‖:=norm_mul _ _
      _ ≤ ‖u n‖*‖t n‖^2:=mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le N.le) (norm_nonneg _)
      _ = ‖u n*t n‖*‖t n‖:=by rw [norm_mul];ring
  have F:=E.add A
  rw [zero_add] at F
  apply F.congr'
  apply Eventually.of_forall
  intro n
  ring
def expMean (L:ℕ) (t:ℂ):ℂ:=(∑ r∈range L,Complex.exp ((r:ℂ)*t))/((L+1:ℕ):ℂ)
theorem actual_geometric (L:ℕ) (t:ℂ):
    (∑ r∈range L,Complex.exp ((r:ℂ)*t))*(Complex.exp t-1)=
       Complex.exp ((L:ℂ)*t)-1:=by
  simp_rw [Complex.exp_natCast_mul]
  exact geom_sum_mul (Complex.exp t) L
theorem nonresonant {L:ℕ→ℕ} {t:ℕ→ℂ} {a:ℂ} (N:a≠0)
    (T:Tendsto t atTop (𝓝 0)) (A:Tendsto (fun n=>((L n+1:ℕ):ℂ)*t n) atTop (𝓝 a)):
    Tendsto (fun n=>expMean (L n) (t n)) atTop (𝓝 ((Complex.exp a-1)/a)):=by
  have U:Tendsto (fun n=>(L n:ℂ)*t n) atTop (𝓝 a):=by
    have E:=A.sub T
    rw [sub_zero] at E
    apply E.congr'
    apply Eventually.of_forall;intro n;push_cast;ring
  have V:=((Complex.continuous_exp.tendsto a).comp U).sub_const 1
  have B:=scaled_exp T A
  have D:=V.div B N
  apply D.congr'
  have C:∀ᶠ n in atTop,((L n+1:ℕ):ℂ)*(Complex.exp (t n)-1)≠0:=
    B.eventually (isOpen_compl_singleton.mem_nhds N)
  filter_upwards [C] with n R
  have M:((L n+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have F:Complex.exp (t n)-1≠0:=fun E=>R (by rw [E,mul_zero])
  change (Complex.exp ((L n:ℂ)*t n)-1)/(((L n+1:ℕ):ℂ)*(Complex.exp (t n)-1))=
    (∑ r∈range (L n),Complex.exp ((r:ℂ)*t n))/((L n+1:ℕ):ℂ)
  rw [←actual_geometric (L n) (t n)]
  field_simp [R,M,F] <;>ring_nf
  apply sum_congr rfl;intro x _;rw [mul_comm (x:ℂ) (t n)]
theorem small_step (L r:ℕ) (t:ℂ) (R:r<L) (H:‖((L+1:ℕ):ℂ)*t‖≤1):
    ‖Complex.exp ((r:ℂ)*t)-1‖≤2*‖((L+1:ℕ):ℂ)*t‖:=by
  have D:‖(r:ℂ)*t‖≤‖((L+1:ℕ):ℂ)*t‖:=by
    rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r≤L+1 by omega)) (norm_nonneg _)
  exact (Complex.norm_exp_sub_one_le (D.trans H)).trans (mul_le_mul_of_nonneg_left D (by norm_num))
theorem resonant_bound (L:ℕ) (t:ℂ) (H:‖((L+1:ℕ):ℂ)*t‖≤1):
    ‖expMean L t-(L:ℂ)/((L+1:ℕ):ℂ)‖≤2*‖((L+1:ℕ):ℂ)*t‖:=by
  unfold expMean
  rw [←sub_div]
  have E:(∑ r∈range L,Complex.exp ((r:ℂ)*t))-(L:ℂ)=
      ∑ r∈range L,(Complex.exp ((r:ℂ)*t)-1):=by
    rw [sum_sub_distrib];simp
  rw [E,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(L+1:ℕ))).mpr
  calc
    ‖∑ r∈range L,(Complex.exp ((r:ℂ)*t)-1)‖≤
      ∑ r∈range L,‖Complex.exp ((r:ℂ)*t)-1‖:=norm_sum_le _ _
    _ ≤ ∑ _r∈range L,2*‖((L+1:ℕ):ℂ)*t‖:=
      sum_le_sum fun r R=>small_step L r t (mem_range.mp R) H
    _ = (L:ℝ)*(2*‖((L+1:ℕ):ℂ)*t‖):=by simp [nsmul_eq_mul]
    _ ≤ 2*‖((L+1:ℕ):ℂ)*t‖*((L+1:ℕ):ℝ):=by
      rw [mul_comm (2*‖((L+1:ℕ):ℂ)*t‖)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ L) (by positivity)
theorem resonant {L:ℕ→ℕ} {t:ℕ→ℂ}
    (I:Tendsto (fun n=>(((L n+1:ℕ):ℂ))⁻¹) atTop (𝓝 0))
    (A:Tendsto (fun n=>((L n+1:ℕ):ℂ)*t n) atTop (𝓝 0)):
    Tendsto (fun n=>expMean (L n) (t n)) atTop (𝓝 1):=by
  have E:Tendsto (fun n=>expMean (L n) (t n)-(L n:ℂ)/((L n+1:ℕ):ℂ)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have B:Tendsto (fun n=>2*‖((L n+1:ℕ):ℂ)*t n‖) atTop (𝓝 0):=by
      simpa only [norm_zero,mul_zero] using A.norm.const_mul 2
    apply squeeze_zero' (Eventually.of_forall fun n=>norm_nonneg _) _ B
    filter_upwards [A.norm.eventually (eventually_lt_nhds (by norm_num:‖(0:ℂ)‖<(1:ℝ)))] with n N
    exact resonant_bound (L n) (t n) N.le
  have F:Tendsto (fun n=>(L n:ℂ)/((L n+1:ℕ):ℂ)) atTop (𝓝 1):=by
    have B:=I.const_sub 1
    rw [sub_zero] at B
    apply B.congr'
    apply Eventually.of_forall;intro n
    have M:((L n+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp [M]
    push_cast
    ring
  have B:=E.add F
  rw [zero_add] at B
  apply B.congr'
  apply Eventually.of_forall;intro n;ring
end AdS5CFT4.Perturbative.BMN.GeometricLimit
#print axioms AdS5CFT4.Perturbative.BMN.GeometricLimit.nonresonant
#print axioms AdS5CFT4.Perturbative.BMN.GeometricLimit.resonant
