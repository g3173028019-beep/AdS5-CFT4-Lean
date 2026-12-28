import AdS5CFT4.Localization.DGWLattice
import AdS5CFT4.Localization.IIBR4Fourier
/-! # Absolutely controlled signed horizontal rows of the theta lift -/
open Real MeasureTheory UpperHalfPlane Set Function Filter
open scoped UpperHalfPlane Topology Matrix
noncomputable section
namespace AdS5CFT4.Localization.DGWRows
open IIBR4Lattice DGWLattice
def w (y a t : ℝ) := cell (π/y*(t^2+a^2))
def periodize (y a x : ℝ) := ∑' d : ℤ,w y a (x+d)
def line (y : ℝ) (c : ℤ) (x : ℝ) := periodize y (c*y) (c*x)
def scale (y : ℝ) := 48*y/π^2
def cap (y : ℝ) := scale y/(y*sqrt y)

theorem coordinates {y : ℝ} (h : 0<y) (x : ℝ) (c d : ℤ) :
    cell (cost (point x y h) ![c,d])=w y (c*y) (c*x+d) := by
  unfold cost EisensteinSeries.eisSummand w
  norm_num [point,Complex.sq_norm,Complex.normSq_apply] <;> congr 1 <;>push_cast <;>ring

theorem split (x y : ℝ) (h : 0<y) : theta (point x y h)=1/4+(1/2)*∑' c : ℤ,line y c x := by
  let z := point x y h
  have H : Summable (fun v : ℤ×ℤ ↦ cell (cost z ![v.1,v.2])) := by
    refine (finTwoArrowEquiv ℤ).summable_iff.mp ((summable_abs_iff.mp (DGWLattice.absolute z)).congr (fun v ↦?_));simp [show ![v 0,v 1]=v from List.ofFn_inj.mp rfl]
  unfold theta;rw [←(finTwoArrowEquiv ℤ).symm.tsum_eq (fun v ↦cell (cost (point x y h) v)),finTwoArrowEquiv_symm_apply,H.tsum_prod]
  congr 2;apply tsum_congr;intro c;apply tsum_congr;intro d;exact coordinates h x c d

theorem weight_bound {y a : ℝ} (hy : 0<y) (ha : y≤|a|) (t : ℝ) : |w y a t|≤scale y*weight a t := by
  let q := t^2+a^2
  have a₀ : a≠0 := abs_pos.1 (hy.trans_le ha)
  have qp : 0<q := by dsimp [q];positivity
  have yp : y≤sqrt q := by
    apply ha.trans;apply (le_sqrt (abs_nonneg _) qp.le).2;rw [sq_abs];dsimp [q];linarith [sq_nonneg t]
  calc
    _ ≤ 48/(π/y*q)^2 := bound (by positivity)
    _ = (scale y*(y/sqrt q))*weight a t := by
      unfold scale weight;change _=(_*(y/sqrt q))*(1/(q*sqrt q));field_simp [pi_ne_zero,hy.ne',qp.ne',(sqrt_pos.2 qp).ne'];rw [sq_sqrt qp.le] <;>ring
    _ ≤ (scale y*1)*weight a t := by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_one (sqrt_pos.2 qp)).2 yp) (by unfold scale;positivity)) (IIBR4Constant.wpos _ _)
    _ = _ := by rw [mul_one]

theorem row_major {y : ℝ} (hy : 0<y) {c : ℤ} (hc : c≠0) (x : ℝ) :
    |line y c x|≤cap y*IIBR4Constant.line y c x := by
  let a := (c:ℝ)*y
  let t := (c:ℝ)*x
  have ac : (1:ℝ)≤|(c:ℝ)| := by exact_mod_cast (Int.one_le_abs hc)
  have ha : y≤|a| := by unfold a;rw [abs_mul,abs_of_pos hy];nlinarith only [mul_le_mul_of_nonneg_right ac hy.le]
  let z := point x y hy
  have S : Summable (fun v : ℤ×ℤ ↦term z ![v.1,v.2]) := by
    refine (finTwoArrowEquiv ℤ).summable_iff.mp ((IIBR4Lattice.absolute z).congr (fun v ↦?_));simp [show ![v 0,v 1]=v from List.ofFn_inj.mp rfl]
  have F : Summable (fun d : ℤ ↦weight a (t+d)) := by
    have J := S.prod_factor c
    change Summable (fun d : ℤ ↦term (point x y hy) ![c,d]) at J
    simp_rw [row hy x] at J
    exact (summable_mul_left_iff (by positivity : y*sqrt y≠0)).mp J
  have hS : 0≤scale y := by unfold scale;positivity
  have D := F.mul_left (scale y)
  have M := D.of_nonneg_of_le (fun d : ℤ ↦abs_nonneg (w y a (t+d))) (fun d ↦weight_bound hy ha _)
  calc
    |line y c x| ≤ ∑' d : ℤ,|w y a (t+d)| := by simpa only [line,periodize,Real.norm_eq_abs,t,a] using norm_tsum_le_tsum_norm (f:=fun d : ℤ ↦w y a (t+d)) (by simpa only [Real.norm_eq_abs] using M)
    _ ≤ ∑' d : ℤ,scale y*weight a (t+d) := M.tsum_le_tsum (fun _ ↦ weight_bound hy ha _) D
    _ = _ := by rw [tsum_mul_left];unfold cap IIBR4Constant.line IIBR4Constant.periodize a t;field_simp [hy.ne',(sqrt_pos.2 hy).ne'] <;>ring

theorem period (y a : ℝ) : Periodic (periodize y a) 1 := by
  intro t;unfold periodize
  have H := (Equiv.addRight (1:ℤ)).tsum_eq (fun d : ℤ ↦w y a (t+d))
  convert H using 1;apply tsum_congr;intro d;congr 1;change t+1+(d:ℝ)=t+((d+1:ℤ):ℝ);push_cast;ring
theorem one (y : ℝ) (c : ℤ) : Periodic (line y c) 1 := by
  intro x;unfold line;rw [mul_add,mul_one];simpa using (period y ((c:ℝ)*y)).int_mul c ((c:ℝ)*x)
theorem short (y : ℝ) {c : ℤ} (hc : c≠0) : Periodic (line y c) (1/(c:ℝ)) := by
  have C : (c:ℝ)≠0 := by exact_mod_cast hc
  intro x;unfold line;rw [mul_add,mul_one_div_cancel C,period]
@[fun_prop] theorem mline (y : ℝ) (c : ℤ) : Measurable (line y c) := by unfold line periodize w;fun_prop

#print axioms row_major
end AdS5CFT4.Localization.DGWRows
