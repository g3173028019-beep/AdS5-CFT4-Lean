import AdS5CFT4.Localization.WindingSaddleIntegral
import AdS5CFT4.Localization.WindingContourCoefficient
import AdS5CFT4.Localization.Center
/-! # Actual normalized Wilson expectation; the contour prefactor is not
an arbitrary additive normalization of a logarithmic differential equation.
The rank source is exactly t_N²=N(1-r)²/r. -/
noncomputable section
open Real Filter MeasureTheory
open Complex (I)
open scoped Topology
namespace AdS5CFT4.Localization.HighWinding
def windingArgument (r : ℝ) : ℝ := (1-r)^2/r
def windingExponent (r : ℝ) : ℝ := windingArgument r/2+1-r-log r
def windingSource (r : ℝ) (N : ℕ) : ℝ :=
  sqrt ((N:ℝ)*windingArgument r)
def windingScaled (r : ℝ) (N : ℕ) : ℝ :=
  sqrt N*(N:ℝ)*Real.exp (-N*windingExponent r)*wilson N (windingSource r N)
theorem arg_pos {r : ℝ} (hr : 0<r) (hr' : r<1) : 0<windingArgument r := by
  unfold windingArgument; positivity
theorem source_sq {r : ℝ} (hr : 0<r) (hr' : r<1) (N : ℕ) :
    windingSource r N^2=(N:ℝ)*windingArgument r :=
  sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (arg_pos hr hr').le)
theorem core_identity {r : ℝ} (hr : 0<r) (hr' : r<1) {N : ℕ} (hN : 0<N) (t : ℝ) :
    saddleCore r (sqrt N) t=
      ((r*Real.exp (-(N:ℝ)*(1-r)):ℝ):ℂ)*
      ((1-circleZ r t)⁻¹^2 * Complex.exp ((((N:ℝ)*windingArgument r:ℝ):ℂ)*circleZ r t/(1-circleZ r t)) * wave (-((N-1:ℕ):ℤ)) t) := by
  have A : ((sqrt (N:ℝ):ℝ):ℂ)^2=N := by rw [←Complex.ofReal_pow,sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have R : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have D := den_ne hr.le hr' t
  have E : (N:ℂ)*windingPhase r t =
      (((N:ℝ)*windingArgument r:ℝ):ℂ)*circleZ r t/(1-circleZ r t)-(N:ℂ)*(1-(r:ℂ))-(N:ℂ)*I*(t:ℂ) := by
    unfold windingPhase windingArgument
    push_cast
    field_simp [R,D]
    unfold circleZ
    ring
  have B : (-(N:ℂ))*I*(t:ℂ)+I*(t:ℂ)=(-((N-1:ℕ):ℤ):ℂ)*I*(t:ℂ) := by
    push_cast;rw [Nat.cast_sub (by omega : 1≤N),Nat.cast_one];ring
  unfold saddleCore windingAmp wave
  rw [A,E,Complex.exp_sub,Complex.exp_sub]
  push_cast
  simp only [neg_mul,Complex.exp_neg]
  have P : circleZ r t=(r:ℂ)*Complex.exp (I*(t:ℂ)) := rfl
  rw [P]
  have B2 : ((N-1:ℕ):ℂ)*I*(t:ℂ)=(N:ℂ)*I*(t:ℂ)-I*(t:ℂ) := by
    rw [Nat.cast_sub (by omega : 1≤N),Nat.cast_one];ring
  rw [B2,Complex.exp_sub,inv_div,inv_pow]
  ring
theorem core_integral {r : ℝ} (hr : 0<r) (hr' : r<1) {N : ℕ} (hN : 0<N) :
    (∫t, saddleCore r (sqrt N) t ∂cut) =
      ((2*π*r^N*Real.exp (-(N:ℝ)*(1-r))*associatedAtNeg N ((N:ℝ)*windingArgument r):ℝ):ℂ) := by
  simp_rw [core_identity hr hr' hN]
  rw [integral_const_mul,exact_coefficient (mul_nonneg (Nat.cast_nonneg _) (arg_pos hr hr').le) hr.le hr',
    show N-1+1=N by omega]
  push_cast
  have E : (r:ℂ)^N=(r:ℂ)^(N-1+1) := by congr 1;omega
  rw [E,pow_succ]
  ring
theorem exact_scaled_wilson {r : ℝ} (hr : 0<r) (hr' : r<1) {N : ℕ} (hN : 0<N) :
    (∫t,saddleWindow r (sqrt N) t)=((2*π*windingScaled r N:ℝ):ℂ) := by
  have Z : (0:ℝ)<N := by exact_mod_cast hN
  rw [exact_rescale (sqrt_pos.2 Z),core_integral hr hr' hN,←Complex.ofReal_mul]
  congr 1
  rw [windingScaled,wilson_associated,source_sq hr hr']
  have E : -(N:ℝ)*windingExponent r + ((N:ℝ)*windingArgument r)/2 =
      -(N:ℝ)*(1-r)+(N:ℝ)*log r := by unfold windingExponent;ring
  have T : Real.exp (-(N:ℝ)*windingExponent r)*Real.exp (((N:ℝ)*windingArgument r)/2)=
      Real.exp (-(N:ℝ)*(1-r))*r^N := by
    rw [←Real.exp_add,E,Real.exp_add,Real.exp_natCast_mul,Real.exp_log hr]
  have Q : 2*π*(sqrt N*(N:ℝ)*Real.exp (-(N:ℝ)*windingExponent r)*
      (Real.exp (((N:ℝ)*windingArgument r)/2)*associatedAtNeg N ((N:ℝ)*windingArgument r)/N)) =
      2*π*sqrt N*(Real.exp (-(N:ℝ)*windingExponent r)*Real.exp (((N:ℝ)*windingArgument r)/2))*
        associatedAtNeg N ((N:ℝ)*windingArgument r) := by field_simp [Z.ne'] 
  rw [Q,T];ring
#print axioms exact_scaled_wilson
end AdS5CFT4.Localization.HighWinding
