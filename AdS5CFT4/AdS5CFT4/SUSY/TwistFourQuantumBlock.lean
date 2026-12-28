import AdS5CFT4.SUSY.OneLoopClosedDiscontinuity
import AdS5CFT4.SUSY.PositivePartialWaves
import Mathlib.Analysis.Complex.RealDeriv

/-! # Actual two-variable twist-four contribution (including descendants)
Every even-spin Dolan–Osborn long wave has the same low seed h=3.
Sum its two antisymmetrized products separately. The result is the exact
two-variable determinant of the known infinite unitarity cut with the
low Gauss seed, not a guessed subleading collinear bootstrap. -/
open Real Filter
open scoped Topology ENNReal
noncomputable section
namespace AdS5CFT4.SUSY.MixedDesc
open OneLoopLC PositiveBlock TwistFour Hahn Blocks

def c (z:ℝ):=cut (1-z)
def f (z:ℝ):=(((gauss 3 3 6).sum (z:ℂ))).re
def w (i:ℕ):=disconnected (2*i)*(gammaSG (2*i))^2/8
def full (x y:ℝ)(i:ℕ):=w i*realWave ((2*i:ℕ)+4:ℝ) 3 x y/(x*y)^4
def det (x y:ℝ):=(x*c x*f y-y*c y*f x)/(x-y)

theorem f_agree {z:ℝ}(p:0≤z)(h:z<1):f z=series 3 z:=by
  have K:=complex_series (h:=(3:ℝ)) (by norm_num) p h
  norm_num at K;exact (congrArg Complex.re K).symm
theorem f₀:f 0=1:=by simp [f,gauss_normalization]

theorem fd₀:HasDerivAt f (3/2) 0:=by
  let p:=gauss 3 3 6
  have rad:‖(0:ℂ)‖ₑ<p.radius:=by
    simpa using (zero_lt_one.trans_le (gauss_radius 3 3 6 (by intro n t;have h:=congrArg Complex.re t;simp at h;linarith [Nat.cast_nonneg (α:=ℝ) n])))
  have S:((slope p).sum 0)=(3/2:ℂ):=by
    rw [←(powers (slope p) (rad.trans_le (slope_radius p))).tsum_eq,tsum_eq_single 0 (fun n h↦by simp [h]),slope_coeff]
    norm_num [p,gauss,ordinaryHypergeometricSeries,ordinaryHypergeometricCoefficient]
  have D:HasDerivAt p.sum (3/2:ℂ) (0:ℂ):=S ▸ slope_deriv p rad
  change HasDerivAt (fun t:ℝ↦(p.sum (t:ℂ)).re) (3/2:ℝ) 0
  exact (D.real_of_complex (z:=0)).congr_deriv (by norm_num)

theorem fcont {z:ℝ}(p:0≤z)(h:z<1):ContinuousAt f z:=by
  have d:‖(z:ℂ)‖ₑ<1:=by
    apply ENNReal.coe_lt_coe.mpr; change ‖(z:ℂ)‖<1;simpa [Complex.norm_real,abs_of_nonneg p] using h
  have H:=slope_deriv (gauss 3 3 6) (d.trans_le (gauss_radius 3 3 6 (by intro n t;have a:=congrArg Complex.re t;simp at a;linarith [Nat.cast_nonneg (α:=ℝ) n])))
  exact H.real_of_complex.continuousAt

theorem col {z:ℝ}(h:0≤z)(p:z<1):HasSum (fun i:ℕ↦w i*spin (2*i) z) (c z):=by
  have H:=(all_spins (V:=1-z) (by linarith) (by linarith)).1.hasSum
  apply H.congr_fun;intro i;simp [w,mode]

theorem atomic (i:ℕ){x y:ℝ}(p:0<x)(h:x<1)(q:0<y)(s:y<1):
   full x y i=(x*(w i*spin (2*i) x)*f y-y*(w i*spin (2*i) y)*f x)/(x-y):=by
  rw [f_agree q.le s,f_agree p.le h];unfold full realWave spin
  have X(t:ℝ):t^((2*i:ℕ)+4:ℝ)=t^(2*i)*t^4:=by
    rw [show ((2*i:ℕ):ℝ)+4=((2*i+4:ℕ):ℝ) by push_cast;rfl,Real.rpow_natCast,pow_add]
  rw [X x,X y,show y^(3:ℝ)=y^3 by exact Real.rpow_natCast y 3,show x^(3:ℝ)=x^3 by exact Real.rpow_natCast x 3]
  field_simp [p.ne',q.ne'] <;>ring

theorem total {x y:ℝ}(p:0<x)(h:x<1)(q:0<y)(s:y<1):HasSum (full x y) (det x y):=by
  have X:=((col p.le h).mul_left x).mul_right (f y)
  have Y:=((col q.le s).mul_left y).mul_right (f x)
  apply ((X.sub Y).div_const (x-y)).congr_fun;intro i;exact atomic i p h q s

theorem c_edge:Tendsto c (𝓝[>] 0) (𝓝 (1/5)):=by
  have J:=((all_spins (V:=1/2) (by norm_num) (by norm_num)).2.summable.norm)
  norm_num at J
  have M:Tendsto (fun z:ℝ↦∑'n:ℕ,z^n*closed n) (𝓝[>] 0) (𝓝 (∑'n:ℕ,(0:ℝ)^n*closed n)):=by
    apply tendsto_tsum_of_dominated_convergence (bound:=fun n:ℕ↦‖(1/2:ℝ)^n*closed n‖) (by simpa using J)
    · intro n;exact ((continuous_id.pow n).mul continuous_const).continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)),eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num:(0:ℝ)<1/2))] with z Z P n
      rw [norm_mul,norm_mul];simp only [Real.norm_eq_abs];rw [abs_of_nonneg (pow_nonneg Z.le _),abs_of_nonneg (by positivity:(0:ℝ)≤(1/2)^n)];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Z.le P.le n) (abs_nonneg _)
  have Q:(∑'n:ℕ,(0:ℝ)^n*closed n)=1/5:=by rw [tsum_eq_single 0 (fun n h↦by simp [h])];norm_num [closed,OneLoopLC.harmonic]
  rw [←Q];apply M.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)),eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num:(0:ℝ)<1))] with z Z P
  change 0<z at Z
  simpa [c] using (all_spins (V:=1-z) (by linarith) (by linarith)).2.tsum_eq

#print axioms total
#print axioms c_edge
end AdS5CFT4.SUSY.MixedDesc
