import AdS5CFT4.SUSY.SchurMajorant
import AdS5CFT4.SUSY.GaussMomentOrder

/-! # Convergent partial waves and the exact diagonal envelope
Passing the shifted coefficient array through a finite prefix retains its
true analytic limit and Euler derivative. The diagonal envelope is a
Wronskian of these very arrays, not a second unproved dominating function. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open AdS5CFT4.SUSY.PositiveBlock AdS5CFT4.SUSY.Blocks Finset Filter
open scoped Topology ENNReal

theorem gaussian_sum {h:ℝ} (hh:0<h) {x:ℂ} (hx:‖x‖<1) :
    HasSum (fun a:ℕ↦x^a*(coeff h a:ℂ)) ((gauss h h (2*h)).sum x) := by
  have rad:‖x‖ₑ<1 := ENNReal.coe_lt_coe.mpr (show ‖x‖₊<1 from hx)
  simpa only [complex_coeff hh] using powers (gauss h h (2*h)) (rad.trans_le (gauss_radius _ _ _ (regular hh)))

theorem shifted_sum {h:ℝ} (hh:0<h) {x:ℂ} (hx:‖x‖<1) (k:ℕ) :
    HasSum (fun a:ℕ↦x^a*(shifted h k a:ℂ)) (x^k*(gauss h h (2*h)).sum x) := by
  apply (hasSum_nat_add_iff' k).mp
  have z : ∑ a∈range k,x^a*(shifted h k a:ℂ)=0 :=
    sum_eq_zero (fun a ha ↦ by rw [shifted_below _ (mem_range.mp ha)];simp)
  rw [z,sub_zero]
  convert (gaussian_sum hh hx).mul_left (x^k) using 1
  funext a;rw [shifted_add,pow_add];ring

def realSeedSum (F:ℕ→ℝ) (r:ℝ) (n:ℕ) := ∑ a∈range n,r^a*F a
def realEulerSum (F:ℕ→ℝ) (r:ℝ) (n:ℕ) := ∑ a∈range n,(a:ℝ)*r^a*F a

theorem shifted_real {h r:ℝ} (hh:0<h) (r0:0≤r) (r1:r<1) (k:ℕ) :
    HasSum (fun a:ℕ ↦ r^a*shifted h k a) (r^k*series h r) := by
  apply (hasSum_nat_add_iff' k).mp
  have z : ∑ a∈range k,r^a*shifted h k a=0 :=
    sum_eq_zero (fun a ha ↦ by rw [shifted_below _ (mem_range.mp ha)];ring)
  rw [z,sub_zero]
  convert (real_sum hh r0 r1).mul_left (r^k) using 1
  funext a;rw [shifted_add,pow_add];ring

theorem shifted_moment {h r:ℝ} (hh:0<h) (r0:0≤r) (r1:r<1) (k:ℕ) :
    HasSum (fun a:ℕ ↦ (a:ℝ)*r^a*shifted h k a) (r^k*((k:ℝ)*series h r+moment h r)) := by
  apply (hasSum_nat_add_iff' k).mp
  have z : ∑ a∈range k,(a:ℝ)*r^a*shifted h k a=0 :=
    sum_eq_zero (fun a ha ↦ by rw [shifted_below _ (mem_range.mp ha)];ring)
  rw [z,sub_zero]
  convert (((real_sum hh r0 r1).mul_left (k:ℝ)).add (moment_sum hh r0 r1)).mul_left (r^k) using 1
  funext a;rw [shifted_add,pow_add];push_cast;ring

theorem envelope_derivative {a b:ℕ} (ba:b<a) (r:ℝ) :
    r*envelope a b r=((a:ℝ)-b)*r^(a+b) := by
  unfold envelope;rw [Nat.cast_sub ba.le]
  have q:r^(a+b-1)*r=r^(a+b) := by rw [←pow_succ];congr 1;omega
  linear_combination ((a:ℝ)-b)*q

theorem derivative_identity (L:ℝ) (k:ℕ) (r:ℝ) (n:ℕ) :
    let A:=shifted (L+k) k;let B:=coeff L
    r*major L k r n=realEulerSum A r n*realSeedSum B r n-realSeedSum A r n*realEulerSum B r n := by
  dsimp only;let A:=shifted (L+k) k;let B:=coeff L
  change _=realEulerSum A r n*realSeedSum B r n-realSeedSum A r n*realEulerSum B r n
  induction n with
  | zero => simp [major,realEulerSum,realSeedSum]
  | succ n ih =>
    rw [major,mul_add,ih,mul_sum]
    have T:(∑b∈range n,r*(schurWeight L k n b*envelope n b r))=
      ((n:ℝ)*r^n*A n*realSeedSum B r n+realEulerSum A r n*(r^n*B n)
        -r^n*A n*realEulerSum B r n-realSeedSum A r n*((n:ℝ)*r^n*B n)) := by
      simp only [realEulerSum,realSeedSum,mul_sum,sum_mul,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl; intro i hi
      rw [mul_left_comm r,envelope_derivative (mem_range.mp hi),pow_add]
      change (A n*B i-A i*B n)*_=_
      ring
    rw [T];simp only [realEulerSum,realSeedSum,sum_range_succ];ring

theorem major_limit {L r:ℝ} {k:ℕ} (L0:0<L) (r0:0<r) (r1:r<1) :
    Tendsto (major L k r) atTop
      (𝓝 (r^k/r*((k:ℝ)*series (L+k) r*series L r+jetMinor L (L+k) r))) := by
  have H0:0<L+k := by positivity
  have G:=(((shifted_moment H0 r0.le r1 k).tendsto_sum_nat).mul (real_sum L0 r0.le r1).tendsto_sum_nat).sub
    (((shifted_real H0 r0.le r1 k).tendsto_sum_nat).mul (moment_sum L0 r0.le r1).tendsto_sum_nat)
  have T:=G.div_const r
  convert T using 1
  · funext n
    change _=(realEulerSum _ _ _*realSeedSum _ _ _-realSeedSum _ _ _*realEulerSum _ _ _)/r
    rw [← derivative_identity, mul_div_cancel_left₀ _ r0.ne']
  · congr 1;unfold jetMinor;ring

#print axioms major_limit
end AdS5CFT4.SUSY.Schur
