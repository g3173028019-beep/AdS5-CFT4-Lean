import AdS5CFT4.Gauge.VectorShearOperators
import AdS5CFT4.Gauge.HotShearMode

/-! # Existence of a true decaying low-momentum shear eigenbranch

λ=sL²/H and p=(kL²/H)². Rather than insert a diffusive dispersion into
the ODE, solve *both* the ingoing-horizon and sourceless-UV conditions:
the frequency and radial derivative are a jointly constructed eigenpair.
Smallness constants here are convenient sufficient estimates, not a
claimed hydrodynamic convergence radius. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorShear
open Real Set Filter MeasureTheory
open scoped Topology NNReal
open ShearVolterra (Seg q q_one)

def good (X : S) := ‖X‖≤1/4
def denom (X : S) := 1+M 3 X
def num (X : S) := M 3 (Q X)
def eig (p : ℝ) (X : S) := -p*(num X/denom X)

theorem denom_lo {X : S} (h : good X) : 3/4≤denom X := by
  have d := abs_le.mp (Mbound 3 X); unfold denom good at *; linarith
private theorem dp {X : S} (h : good X) : 0<denom X := by linarith [denom_lo h]
private theorem qnorm {X : S} (h : good X) : ‖Q X‖≤5/4 := by
  have v := norm_sub_norm_le (Q X) (1:S)
  rw [norm_one] at v; unfold good at h; linarith [Q_one_diff X]
private theorem nb {X : S} (h : good X) : |num X|≤5/4 := (Mbound _ _).trans (qnorm h)
private theorem ratio_bound {X : S} (h : good X) : |num X/denom X|≤2 := by
  rw [abs_div,abs_of_pos (dp h),div_le_iff₀ (dp h)]
  linarith [nb h,denom_lo h]
theorem eig_bound (p : ℝ) {X : S} (h : good X) : |eig p X|≤2*|p| := by
  rw [eig,abs_mul,abs_neg,mul_comm]; exact mul_le_mul_of_nonneg_right (ratio_bound h) (abs_nonneg _)

private theorem d_diff (X Y : S) : |denom X-denom Y|≤‖X-Y‖ := by
  simpa only [denom,add_sub_add_left_eq_sub,←M_sub] using Mbound 3 (X-Y)
private theorem n_diff (X Y : S) : |num X-num Y|≤‖X-Y‖ := by
  unfold num; rw [←M_sub]; exact (Mbound _ _).trans (Q_lip _ _)

theorem eig_lip (p : ℝ) {X Y : S} (hx : good X) (hy : good Y) :
    |eig p X-eig p Y|≤6*|p| *‖X-Y‖ := by
  have id : num X/denom X-num Y/denom Y =
      ((num X-num Y)+(num Y/denom Y)*(denom Y-denom X))/denom X := by
    field_simp [(dp hx).ne',(dp hy).ne']; ring
  have d := d_diff X Y
  have e : |(num Y/denom Y)*(denom Y-denom X)| ≤ 2*‖X-Y‖ := by
    rw [abs_mul,abs_sub_comm (denom Y)]
    exact mul_le_mul (ratio_bound hy) d (abs_nonneg _) (by norm_num)
  have l : |num X/denom X-num Y/denom Y|≤6*‖X-Y‖ := by
    rw [id,abs_div,abs_of_pos (dp hx),div_le_iff₀ (dp hx)]
    have a := abs_add_le (num X-num Y) ((num Y/denom Y)*(denom Y-denom X))
    have b := n_diff X Y
    calc
      _ ≤ 3*‖X-Y‖ := by linarith only [a,b,e]
      _ ≤ (6*denom X)*‖X-Y‖ := mul_le_mul_of_nonneg_right (by linarith [denom_lo hx]) (norm_nonneg _)
      _ = _ := by ring
  rw [eig,eig,←mul_sub,abs_mul,abs_neg]
  exact (mul_le_mul_of_nonneg_left l (abs_nonneg p)).trans_eq (by ring)

def U (p : ℝ) (X : S) := eig p X • X
def V (p : ℝ) (X : S) := U p X + p • Q X

private theorem U_bound (p : ℝ) {X : S} (h : good X) : ‖U p X‖≤|p|/2 := by
  rw [U,norm_smul,Real.norm_eq_abs]; have a := mul_le_mul (eig_bound p h) h (norm_nonneg X) (by positivity)
  linarith
private theorem V_bound (p : ℝ) {X : S} (h : good X) : ‖V p X‖≤2*|p| := by
  have a := norm_add_le (U p X) (p • Q X)
  rw [norm_smul,Real.norm_eq_abs] at a; unfold V
  linarith [U_bound p h,mul_le_mul_of_nonneg_left (qnorm h) (abs_nonneg p),abs_nonneg p]

private theorem U_lip (p : ℝ) {X Y : S} (hx : good X) (hy : good Y) :
    ‖U p X-U p Y‖ ≤ 4*|p| *‖X-Y‖ := by
  rw [U,U,show eig p X•X-eig p Y•Y=eig p X•(X-Y)+(eig p X-eig p Y)•Y by module]
  have d := norm_add_le (eig p X•(X-Y)) ((eig p X-eig p Y)•Y)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at d
  have l := mul_le_mul_of_nonneg_right (eig_bound p hx) (norm_nonneg (X-Y))
  have r := mul_le_mul (eig_lip p hx hy) hy (norm_nonneg Y) (by positivity)
  nlinarith [mul_nonneg (abs_nonneg p) (norm_nonneg (X-Y))]
private theorem V_lip (p : ℝ) {X Y : S} (hx : good X) (hy : good Y) :
    ‖V p X-V p Y‖ ≤ 5*|p| *‖X-Y‖ := by
  rw [V,V,show U p X+p•Q X-(U p Y+p•Q Y)=(U p X-U p Y)+p•(Q X-Q Y) by module]
  have d := norm_add_le (U p X-U p Y) (p•(Q X-Q Y))
  rw [norm_smul,Real.norm_eq_abs] at d
  linarith [mul_le_mul_of_nonneg_left (Q_lip X Y) (abs_nonneg p),U_lip p hx hy]

def coeff (x : Seg) : ℝ := (x:ℝ)*(1+x+x^2)
private theorem cb (x : Seg) : |coeff x| ≤ 3 := by
  have a := x.property.1; have b := x.property.2
  rw [abs_of_nonneg (by unfold coeff; positivity : 0≤coeff x)]
  dsimp [coeff]; nlinarith [pow_le_one₀ a b (n:=2),pow_le_one₀ a b (n:=3)]

def core (B C : S) : S where
  toFun x := (-R 0 B x + coeff x*A C x-R 3 C x)/q x
  continuous_toFun := by
    have c : Continuous coeff := by unfold coeff; fun_prop
    apply (((R 0 B).continuous.neg.add (c.mul (A C).continuous)).sub (R 3 C).continuous).div
    · unfold q; fun_prop
    · intro x; exact (zero_lt_one.trans_le (q_one x)).ne'

private theorem core_bound (B C : S) : ‖core B C‖ ≤ ‖B‖+4*‖C‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr; intro x
  change |(-R 0 B x+coeff x*A C x-R 3 C x)/q x|≤_
  rw [abs_div,abs_of_nonneg (zero_le_one.trans (q_one _))]
  apply (div_le_self (abs_nonneg _) (q_one _)).trans
  have n := abs_sub_le (-R 0 B x+coeff x*A C x) (0:ℝ) (R 3 C x)
  have m := abs_add_le (-R 0 B x) (coeff x*A C x)
  simp only [sub_zero,zero_sub,abs_neg,abs_mul] at n m
  have p := mul_le_mul (cb x) (((A C).norm_coe_le_norm x).trans (Abound C)) (abs_nonneg _) (by norm_num)
  have b := ((R 0 B).norm_coe_le_norm x).trans (Rbound _ B)
  have e := ((R 3 C).norm_coe_le_norm x).trans (Rbound _ C)
  simp only [Real.norm_eq_abs] at p b e
  linarith

private theorem core_sub (B C D E : S) : core B C-core D E=core (B-D) (C-E) := by
  ext x; simp [core,R_sub,A_sub]; ring

def iterate (p : ℝ) (X : S) := core (U p X) (V p X)
theorem iterate_bound (p : ℝ) {X : S} (hx : good X) : ‖iterate p X‖≤9*|p| := by
  have c := core_bound (U p X) (V p X)
  unfold iterate; linarith [U_bound p hx,V_bound p hx,abs_nonneg p]
theorem iterate_lip (p : ℝ) {X Y : S} (hx : good X) (hy : good Y) :
    ‖iterate p X-iterate p Y‖≤24*|p| *‖X-Y‖ := by
  rw [iterate,iterate,core_sub]
  have c := core_bound (U p X-U p Y) (V p X-V p Y)
  linarith [U_lip p hx hy,V_lip p hx hy]

theorem core_estimate (B C : S) : ‖core B C‖≤‖B‖+4*‖C‖ := core_bound B C
theorem core_difference (B C D E : S) : core B C-core D E=core (B-D) (C-E) := core_sub B C D E

#print axioms eig_lip
#print axioms iterate_lip
end AdS5CFT4.Gauge.VectorShear
