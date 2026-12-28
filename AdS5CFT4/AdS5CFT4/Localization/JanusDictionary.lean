import AdS5CFT4.Localization.JanusSphere
import AdS5CFT4.Localization.JanusRadial
/-! # Independent cutoff integral and S⁴ entropy dictionary
The finite FG coefficients and quantized G₁₀/R radius relation are
physical input, while the original harmonic strip area, radial
hemisphere, angular integral and universal intercept are derived.
The cutoff is continuously capped outside the small-t region; that
changes only the perimeter coefficient, not the finite intercept.
-/
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.JanusDictionary
open JanusStrip JanusCutoff JanusRadial
def clamp(t:ℝ):=min 1 |t|
theorem clamp_nonnegative(t:ℝ):0≤ clamp t:=le_min (by norm_num) (abs_nonneg _)
theorem clamp_le(t:ℝ):clamp t≤ 1:=min_le_left _ _
theorem fg_le (d y:ℝ):0≤ fg d y ∧ fg d y≤ 5/16:=by
  have H:|cos (2*y)*tanh d|≤ 1:=by rw [abs_mul];exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_tanh_lt_one _).le
  have X:=abs_le.mp H
  unfold fg;constructor <;>linarith [X.1,X.2]
theorem safe (d y t:ℝ):0<1-fg d y*(clamp t)^2:=by
  have C:0≤ clamp t:=clamp_nonnegative _
  have T:clamp t≤ 1:=clamp_le _
  have H:(clamp t)^2≤ 1:=by nlinarith only [sq_nonneg (clamp t-1),mul_nonneg C (sub_nonneg.mpr T),T]
  have K:=mul_le_mul (fg_le d y).2 H (sq_nonneg _) (by norm_num : 0≤(5/16:ℝ))
  linarith
def actual (d t:ℝ):ℝ:=∫ y in (0:ℝ)..π/2,angular y*regular (cosh d) (fg d y) (fg 0 y) (clamp t)
set_option maxHeartbeats 500000 in
theorem actual_cont (d:ℝ):Continuous (actual d):=by
  let t:ℝ×ℝ→ℝ:=fun p ↦clamp p.1
  let a:ℝ×ℝ→ℝ:=fun p ↦fg d p.2
  let b:ℝ×ℝ→ℝ:=fun p ↦fg 0 p.2
  let h:ℝ×ℝ→ℝ:=fun p ↦angular p.2
  let A:ℝ×ℝ→ℝ:=fun p ↦1-a p*(t p)^2
  let B:ℝ×ℝ→ℝ:=fun p ↦1-b p*(t p)^2
  have Ct:Continuous t:=by dsimp [t,clamp];fun_prop
  have Ca:Continuous a:=by dsimp [a,fg];fun_prop
  have Cb:Continuous b:=by dsimp [b,fg];fun_prop
  have Ch:Continuous h:=by dsimp [h,angular];fun_prop
  have CA:Continuous A:=continuous_const.sub (Ca.mul (Ct.pow 2))
  have CB:Continuous B:=continuous_const.sub (Cb.mul (Ct.pow 2))
  have NA:∀p,A p≠0:=fun p ↦(safe d p.2 p.1).ne'
  have NB:∀p,B p≠0:=fun p ↦(safe 0 p.2 p.1).ne'
  have Clog:Continuous (fun p ↦2*(log (A p)-log (B p))):=((CA.log NA).sub (CB.log NB)).const_mul 2
  have Cdif:Continuous (fun p ↦4*(b p-a p)):=(Cb.sub Ca).const_mul 4
  have Cquad:Continuous (fun p ↦2*((a p)^2-(b p)^2)*(t p)^2):=(((Ca.pow 2).sub (Cb.pow 2)).const_mul 2).mul (Ct.pow 2)
  have Cf:Continuous (fun p ↦(t p)^2/(8*cosh d^2*(A p)^2)):=
    (Ct.pow 2).div ((CA.pow 2).const_mul _) (fun p ↦mul_ne_zero (by positivity) (pow_ne_zero _ (NA p)))
  have Cg:Continuous (fun p ↦(t p)^2/(8*(B p)^2)):=
    (Ct.pow 2).div ((CB.pow 2).const_mul _) (fun p ↦mul_ne_zero (by norm_num) (pow_ne_zero _ (NB p)))
  have E:Continuous (fun p:ℝ×ℝ ↦angular p.2*regular (cosh d) (fg d p.2) (fg 0 p.2) (clamp p.1)):=
    Ch.mul (((((continuous_const.add Clog).add Cdif).add Cquad).sub Cf).add Cg)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' E _ _
theorem actual_zero(d:ℝ):actual d 0=π/16*log (cosh d):=by
  unfold actual;have E(y:ℝ):angular y*regular (cosh d) (fg d y) (fg 0 y) (clamp 0)=
      angular y*(log (cosh d)+cos (2*y)*tanh d/4):=by
    rw [show clamp 0=0 by simp [clamp],at_zero];unfold fg;rw [tanh_zero];ring
  simp_rw [E];exact angular_constant d
theorem actual_cutoff(d t:ℝ)(T:0< t)(B:t≤ 1):
    actual d t=∫y in (0:ℝ)..π/2,angular y*delta (cosh d) (fg d y) (fg 0 y) t:=by
  unfold actual
  have S:clamp t=t:=by unfold clamp;rw [abs_of_pos T,min_eq_right B]
  simp_rw [←exact (cosh_pos d) (show 0<clamp t by rw [S];exact T) (safe d _ t) (safe 0 _ t),S]
def coefficient(N:ℕ):ℝ:=8*(N:ℝ)^2/π
def D₀(N:ℕ)(d:ℝ):ℝ:= -(N:ℝ)^2/2*log (cosh d)
theorem gravitational(N:ℕ)(d T:ℝ):
    Tendsto (fun t ↦coefficient N*(raw (actual d) T t-perimeter (actual d) T t)) (𝓝[>] 0) (𝓝 (D₀ N d)):=by
  have L:=(finite _ (actual_cont d) T).const_mul (coefficient N)
  rw [actual_zero] at L
  have E:coefficient N * -(π/16*log (cosh d))=D₀ N d:=by
    unfold D₀ coefficient;field_simp [pi_ne_zero] <;> ring
  rw [E] at L;exact L
theorem finite_rank {N:ℕ}(N0:0< N)(a t d:ℝ):
    JanusSphere.entropy N (JanusSphere.ray a (t+d)) (JanusSphere.ray a (t-d))=
      (1-1/(N:ℝ)^2)*D₀ N d:=by
  rw [JanusSphere.vertical N0];unfold D₀
  have E:((N^2-1:ℕ):ℝ)=(N:ℝ)^2-1:=by rw [Nat.cast_sub (Nat.one_le_pow 2 N N0),Nat.cast_pow,Nat.cast_one]
  rw [E];field_simp [show (N:ℝ)≠0 by exact_mod_cast N0.ne'] <;> ring
theorem mismatch {N:ℕ}(N0:0< N)(a t d:ℝ):
    JanusSphere.entropy N (JanusSphere.ray a (t+d)) (JanusSphere.ray a (t-d))-D₀ N d=
      log (cosh d)/2:=by
  rw [finite_rank N0];unfold D₀;field_simp [show (N:ℝ)≠0 by exact_mod_cast N0.ne'] <;> ring
#print axioms actual_cutoff
#print axioms gravitational
#print axioms finite_rank
#print axioms mismatch
end AdS5CFT4.Localization.JanusDictionary
