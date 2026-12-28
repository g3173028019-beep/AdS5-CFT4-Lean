import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Literal scalar bulk bubble at separated H5 points, unit AdS radius.
The original normalized geodesic Green (including unit flux and KG)
is independently checked historically in SplitHarmonicRadialGreen.
Here the real closed form is converted to the small geodesic root,
and its product is summed with actual positive discrete weights.
Compare arXiv:1112.4845 Eq.90 at h=2, not used to prove the series. -/
noncomputable section
namespace AdS5CFT4.Protected.BulkBubbleAdS5
open Real Filter Finset
open scoped Topology

def packet (a b:ℝ)(n:ℕ):ℝ:=((n:ℝ)+1)*(a+n-1)*(b+n-1)
def top (a b:ℝ)(n:ℕ):ℝ:=packet a b n*(a+b+n-3)/(a+b+2*n-3)
def bot (a b:ℝ)(n:ℕ):ℝ:=packet a b n*(a+b+n-3)/(a+b+2*n-1)
def coeff (a b:ℝ)(n:ℕ):ℝ:=(a-1)*(b-1)+2*n*(a+b+n-3)
def weight (a b:ℝ)(n:ℕ):ℝ:=packet a b n*(a+b+n-3)/(2*π^2*(a+b+2*n-1)*(a+b+2*n-3))
def numer (a q:ℝ):ℝ:=a-1-(a-3)*q

theorem weight_pos (a b:ℝ)(ha:2≤a)(hb:2≤b)(n:ℕ):0<weight a b n:=by
  have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
  have h1:0<a+(n:ℝ)-1:=by linarith
  have h2:0<b+(n:ℝ)-1:=by linarith
  have h3:0<a+b+(n:ℝ)-3:=by linarith
  have h4:0<a+b+2*(n:ℝ)-1:=by linarith
  have h5:0<a+b+2*(n:ℝ)-3:=by linarith
  unfold weight packet;positivity
lemma row_zero (a b:ℝ)(ha:2≤a)(hb:2≤b):top a b 0=coeff a b 0:=by
  unfold top packet coeff
  push_cast
  field_simp [show a+b-3≠0 by linarith] <;>ring
lemma row_succ (a b:ℝ)(ha:2≤a)(hb:2≤b)(n:ℕ):
    top a b (n+1)-coeff a b (n+1)=bot a b n:=by
  have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
  unfold top coeff bot packet
  push_cast
  have D:a+b+2*((n:ℝ)+1)-3≠0:=by linarith
  have E:a+b+2*(n:ℝ)-1≠0:=by linarith
  rw [show a+b+2*((n:ℝ)+1)-3=a+b+2*(n:ℝ)-1 by ring]
  field_simp [E] <;> ring_nf
  field_simp [show -1+(n:ℝ)*2+a+b≠0 by linarith] <;> ring
lemma packet_nonneg (a b:ℝ)(ha:2≤a)(hb:2≤b)(n:ℕ):0≤packet a b n:=by
  have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
  have h1:0≤a+(n:ℝ)-1:=by linarith
  have h2:0≤b+(n:ℝ)-1:=by linarith
  unfold packet;positivity
lemma bot_bound (a b:ℝ)(ha:2≤a)(hb:2≤b)(n:ℕ):0≤bot a b n ∧ bot a b n≤packet a b n:=by
  have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
  have H:=packet_nonneg a b ha hb n
  have J:0≤a+b+(n:ℝ)-3:=by linarith
  have K:0<a+b+2*(n:ℝ)-1:=by linarith
  unfold bot
  refine ⟨div_nonneg (mul_nonneg H J) K.le,(div_le_iff₀ K).2 ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) H
lemma bot_summable (a b q:ℝ)(ha:2≤a)(hb:2≤b)(hq:0≤q)(h1:q<1):
    Summable (fun n:ℕ=>bot a b n*q^n) :=by
  have Q:‖q‖<1:=by rwa [Real.norm_eq_abs,abs_of_nonneg hq]
  have S0:Summable (fun n:ℕ=>q^n):=(hasSum_geometric_of_lt_one hq h1).summable
  have S1:=summable_pow_mul_geometric_of_norm_lt_one 1 Q
  have S2:=summable_pow_mul_geometric_of_norm_lt_one 2 Q
  have S3:=summable_pow_mul_geometric_of_norm_lt_one 3 Q
  have P:Summable (fun n:ℕ=>packet a b n*q^n):=by
    convert (((S0.mul_left ((a-1)*(b-1))).add (S1.mul_left ((a-1)*(b-1)+a+b-2))).add (S2.mul_left (a+b-1))).add S3 using 1
    funext n;unfold packet;ring
  exact Summable.of_nonneg_of_le (fun n=>mul_nonneg (bot_bound a b ha hb n).1 (pow_nonneg hq n)) (fun n=>mul_le_mul_of_nonneg_right (bot_bound a b ha hb n).2 (pow_nonneg hq n)) P
lemma coeff_sum (a b q:ℝ)(hq:0≤q)(h1:q<1):
    HasSum (fun n:ℕ=>coeff a b n*q^n) (numer a q*numer b q/(1-q)^3):=by
  have Q:‖q‖<1:=by rwa [Real.norm_eq_abs,abs_of_nonneg hq]
  have S0:=hasSum_geometric_of_lt_one hq h1
  have S1:=hasSum_coe_mul_geometric_of_norm_lt_one Q
  have S2:=hasSum_sq_mul_geometric_of_norm_lt_one Q
  convert ((S0.mul_left ((a-1)*(b-1))).add (S1.mul_left (2*(a+b-3)))).add (S2.mul_left 2) using 1
  · funext n;unfold coeff;ring
  · unfold numer;field_simp [show 1-q≠0 by linarith] <;> ring

theorem actual_row_sum (a b q:ℝ)(ha:2≤a)(hb:2≤b)(hq:0≤q)(h1:q<1):
    HasSum (fun n:ℕ=>top a b n*q^n-bot a b n*q^(n+1)) (numer a q*numer b q/(1-q)^3):=by
  let F:ℕ→ℝ:=fun n=>(top a b n-coeff a b n)*q^n
  let B:ℕ→ℝ:=fun n=>bot a b n*q^(n+1)
  have BS:Summable B:=by
    convert (bot_summable a b q ha hb hq h1).mul_right q using 1
    funext n;unfold B;rw [pow_succ];ring
  have BT:=BS.hasSum
  have FT:HasSum (fun n:ℕ=>F (n+1)) (∑' n,B n):=by
    convert BT using 1
    funext n;unfold F B;rw [row_succ a b ha hb n]
  have F0:F 0=0:=by simp [F,row_zero a b ha hb]
  have FS:HasSum F (∑' n,B n):=by
    have H:=(hasSum_nat_add_iff (f:=F) 1).mp FT
    simpa [F0] using H
  convert ((FS.sub BT).add (coeff_sum a b q hq h1)) using 1
  · funext n;unfold F B;ring
  · ring

def green (a r:ℝ):ℝ:=r^a*numer a (r^2)/(2*π^2*(1-r^2)^3)
/-- The genuine sum of separated scalar Green functions over all
  two-particle double-trace energies, not only their leading powers. -/
theorem actual_product (a b r:ℝ)(ha:2≤a)(hb:2≤b)(hr:0<r)(h1:r<1):
    HasSum (fun n:ℕ=>weight a b n*green (a+b+2*n) r) (green a r*green b r):=by
  have hr2:r^2<1:=by nlinarith [mul_pos hr (sub_pos.mpr h1)]
  have J:1-r^2≠0:=by linarith
  have H:=(actual_row_sum a b (r^2) ha hb (sq_nonneg r) hr2).mul_left (r^(a+b)/(4*π^4*(1-r^2)^3))
  convert H using 1
  · funext n
    have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
    have D:a+b+2*(n:ℝ)-1≠0:=by linarith
    have E:a+b+2*(n:ℝ)-3≠0:=by linarith
    have R:r^(a+b+2*(n:ℝ))=r^(a+b)*(r^2)^n:=by
      rw [Real.rpow_add hr,show (2*(n:ℝ))=((2*n:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast,pow_mul]
    unfold green weight numer top bot
    rw [R,pow_succ (r^2) n]
    generalize h : a+b+2*(n:ℝ) = z
    have Z1:z-1≠0:=h ▸ D
    have Z3:z-3≠0:=h ▸ E
    field_simp [Z1,Z3,J,Real.pi_ne_zero] <;>ring
  · unfold green
    rw [Real.rpow_add hr]
    field_simp [J,Real.pi_ne_zero] <;> ring

def geodesic (a s:ℝ):ℝ:=Real.exp (-(a-2)*s)*((a-2)*Real.sinh s+Real.cosh s)/(8*π^2*(Real.sinh s)^3)
lemma actual_hyperbolic (a s:ℝ)(hs:0<s):geodesic a s=green a (Real.exp (-s)):=by
  let r:=Real.exp (-s)
  have hr:0<r:=Real.exp_pos _
  have h1:r<1:=Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  have J:1-r^2≠0:=by nlinarith [mul_pos hr (sub_pos.mpr h1)]
  have E:Real.exp (-(a-2)*s)=r^(a-2):=by
    unfold r;rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp];congr 1;ring
  have S:Real.sinh s=(1-r^2)/(2*r):=by
    unfold r;rw [Real.sinh_eq,Real.exp_neg];field_simp [(Real.exp_pos s).ne'] <;> ring
  have C:Real.cosh s=(1+r^2)/(2*r):=by
    unfold r;rw [Real.cosh_eq,Real.exp_neg];field_simp [(Real.exp_pos s).ne'] <;> ring
  have R:r^a=r^(a-2)*r^2:=by
    rw [←Real.rpow_two r,←Real.rpow_add hr];congr 1;ring
  change geodesic a s=green a r
  unfold geodesic green numer
  rw [E,S,C,R]
  field_simp [J,hr.ne',Real.pi_ne_zero] <;> ring

theorem physical_bubble (a b s:ℝ)(ha:2≤a)(hb:2≤b)(hs:0<s):
    HasSum (fun n:ℕ=>weight a b n*geodesic (a+b+2*n) s) (geodesic a s*geodesic b s):=by
  simp_rw [actual_hyperbolic _ s hs]
  exact actual_product a b _ ha hb (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))
#print axioms weight_pos
#print axioms actual_row_sum
#print axioms actual_product
#print axioms actual_hyperbolic
#print axioms physical_bubble
end AdS5CFT4.Protected.BulkBubbleAdS5
