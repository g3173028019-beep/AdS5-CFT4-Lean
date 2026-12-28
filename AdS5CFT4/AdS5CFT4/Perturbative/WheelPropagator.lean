import AdS5CFT4.Perturbative.WheelSphereHarmonics
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Genuine R⁴ propagator and its convergent angular resolution

The Gegenbauer coefficients here sum to |X−Y|⁻² itself, not merely an
angular expansion postulate. For distinct radii the expansion is uniformly
absolutely convergent on the entire dot-product interval [−1,1]. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Wheel
open Real Set Filter MeasureTheory Polynomial Polynomial.Chebyshev
open scoped Topology
set_option linter.unusedSimpArgs false

theorem wave_bound (n:ℕ) {x:ℝ} (h:x∈Icc (-1) 1) : |wave n x|≤(n:ℝ)+1:=by
  induction n with
  | zero=>simp [wave]
  | succ n ih=>
    have P : (T ℝ ((n:ℤ)+1)).eval x=cos (((n:ℝ)+1)*arccos x):=by
      calc
        _=(T ℝ ((n:ℤ)+1)).eval (cos (arccos x)):=by rw [cos_arccos h.1 h.2]
        _=_:=by rw [T_real_cos];push_cast;rfl
    have E:wave (n+1) x=x*wave n x+cos (((n:ℝ)+1)*arccos x):=by
      change (U ℝ ((n:ℤ)+1)).eval x=_
      rw [U_eq_X_mul_U_add_T];simp only [eval_add,eval_mul,eval_X,P,wave]
    rw [E,Nat.cast_succ]
    apply (abs_add_le _ _).trans;apply add_le_add _ (abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩)
    rw [abs_mul];calc
      _≤1 * |wave n x|:=mul_le_mul_of_nonneg_right (abs_le.mpr h) (abs_nonneg _)
      _≤_:=by simpa using ih

def spectral (r:ℝ) (n:ℕ) (x:ℝ) :=r^n*wave n x
def trunc (r:ℝ) (N:ℕ) (x:ℝ) :=∑j∈Finset.range N,spectral r j x
def resolvent (r x:ℝ) :=1/(1-2*r*x+r^2)

theorem majorant {r:ℝ} (H:0≤r) (R:r<1) : Summable (fun n:ℕ=>((n:ℝ)+1)*r^n):=by
  have A:=summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa [Real.norm_eq_abs,abs_of_nonneg H] using R : ‖r‖<1)
  have B:=summable_geometric_of_lt_one H R
  simpa [add_mul] using A.add B
theorem spectral_bound {r x:ℝ} (H:0≤r) (h:x∈Icc (-1) 1) (n:ℕ) :
    ‖spectral r n x‖≤((n:ℝ)+1)*r^n:=by
  simp only [spectral,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg H,mul_comm (r^n)]
  exact mul_le_mul_of_nonneg_right (wave_bound n h) (pow_nonneg H _)

theorem series_physical {r x:ℝ} (H:0≤r) (R:r<1) (h:x∈Icc (-1) 1) :
    HasSum (fun n=>spectral r n x) (resolvent r x):=by
  let a:=fun n=>spectral r n x
  have S : Summable a:=(majorant H R).of_norm_bounded (spectral_bound H h)
  have S1 :=S.comp_injective (i:=fun n:ℕ=>n+1) (fun i j ij=>by dsimp at ij;omega)
  change Summable (fun n:ℕ=>a (n+1)) at S1
  have W (n:ℕ) : a (n+1+1)=2*r*x*a (n+1)-r^2*a n:=by
    change r^(n+1+1)*(U ℝ ((n:ℤ)+2)).eval x=_
    rw [U_add_two];simp [a,spectral,wave,pow_succ];push_cast;ring
  have M: (∑'i,a (i+1+1))=2*r*x*(∑' i,a (i+1))-r^2*(∑'i,a i):=by
    simp_rw [W];rw [((S1.mul_left _).tsum_sub (S.mul_left _)),←S1.tsum_mul_left,←S.tsum_mul_left]
  have A:a 0=1:=by simp [a,spectral,wave]
  have B:a 1=2*r*x:=by simp [a,spectral,wave];ring
  have J:=S.tsum_eq_zero_add;have K:=S1.tsum_eq_zero_add
  change (∑' i,a (i+1))=a 1+∑' i,a (i+1+1) at K
  rw [A] at J;rw [B,M] at K
  have Q:0<1-2*r*x+r^2:=by nlinarith [mul_nonneg H (sub_nonneg.mpr h.2),sq_pos_of_pos (sub_pos.mpr R)]
  have F:(∑'n,a n)=resolvent r x:=by
    unfold resolvent;apply (eq_div_iff Q.ne').mpr;linear_combination (1-2*r*x)*J+K
  rw [←F];exact S.hasSum

theorem uniform {r:ℝ} (H:0≤r) (R:r<1) :
    TendstoUniformlyOn (trunc r) (resolvent r) atTop (Icc (-1) 1):=by
  have W:=tendstoUniformlyOn_tsum_nat (majorant H R) (fun n x h=>spectral_bound H h n)
  exact W.congr_right (fun x h=>(series_physical H R h).tsum_eq)

def propagator (r s x:ℝ) :=1/(r^2+s^2-2*r*s*x)
def ratio (a b:ℝ) :=exp (-|a-b|)
theorem ratio_good {a b:ℝ} (h:a≠b) : 0<ratio a b ∧ ratio a b<1:=by
  exact ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr (sub_ne_zero.mpr h)))⟩
theorem physical_edge (a b x:ℝ) :
    exp a*exp b*propagator (exp a) (exp b) x=ratio a b*resolvent (ratio a b) x:=by
  rcases le_total a b with H|H
  · have Q:ratio a b=exp a/exp b:=by unfold ratio;rw [abs_of_nonpos (sub_nonpos.mpr H),neg_neg,exp_sub]
    rw [Q];unfold propagator resolvent;field_simp;ring
  · have Q:ratio a b=exp b/exp a:=by unfold ratio;rw [abs_of_nonneg (sub_nonneg.mpr H),neg_sub,exp_sub]
    rw [Q];unfold propagator resolvent;field_simp;ring

end AdS5CFT4.Perturbative.Wheel
#print axioms AdS5CFT4.Perturbative.Wheel.series_physical
#print axioms AdS5CFT4.Perturbative.Wheel.uniform
