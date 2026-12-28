import AdS5CFT4.Localization.FermiCoupling

/-! # Quantitative annealed-to-linear comparison for the actual fugacity
No replacement of log〈det〉 by 〈log det〉 on faith. The occupied eigenwave
means make the log tangent term integrate to zero. The total second-order
error is bounded by the prior Christoffel–Darboux leakage. -/
open Real Set Finset Filter MeasureTheory Matrix
open scoped Topology BigOperators Matrix Polynomial
noncomputable section
namespace AdS5CFT4.Localization.FermiSpectrum
open WilsonMultiplicative ExteriorWilson DoubleWilson HermiteKernel

def logTest (y x : ℝ) := log (1+y*x)

theorem logTest_bounds {y x : ℝ} (hy : 0≤y) (hx : 0≤x) : 0≤logTest y x ∧ logTest y x≤y*x := by
  have h := mul_nonneg hy hx
  unfold logTest
  exact ⟨log_nonneg (by linarith), by linarith [log_le_sub_one_of_pos (show 0<1+y*x by linarith)]⟩

theorem tangent_gap {y a x : ℝ} (hy : 0≤y) (ha : 0≤a) (hx : 0≤x) :
    0≤logTest y a+y/(1+y*a)*(x-a)-logTest y x ∧
    logTest y a+y/(1+y*a)*(x-a)-logTest y x≤y^2*(x-a)^2 := by
  let v := (1+y*x)/(1+y*a)
  have A : 0<1+y*a := by positivity
  have X : 0<1+y*x := by positivity
  have h : 0<v := div_pos X A
  have ev : v-1=y/(1+y*a)*(x-a) := by unfold v;field_simp;ring
  have lv : log v=logTest y x-logTest y a := log_div X.ne' A.ne'
  have u := log_le_sub_one_of_pos h
  have l := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at l
  have vgap : v-1+(v⁻¹-1)=(y^2*(x-a)^2)/((1+y*a)*(1+y*x)) := by unfold v;field_simp;ring
  have den : 1≤(1+y*a)*(1+y*x) := one_le_mul_of_one_le_of_one_le (by nlinarith [mul_nonneg hy ha])
    (by nlinarith [mul_nonneg hy hx])
  have B := div_le_self (show 0≤y^2*(x-a)^2 by positivity) den
  constructor <;> linarith

def linear (N : ℕ) (t y : ℝ) :=
  ∑ j,∫ x,rotate N t j x^2*logTest y (exp (t*x)) ∂stdGaussian

def annealed (N : ℕ) (t y : ℝ) := log ((generating N t).eval y)

theorem rotated_log_int (N : ℕ) (t : ℝ) {y : ℝ} (hy : 0≤y) (j : Fin N) :
    Integrable (fun x ↦ rotate N t j x^2*logTest y (exp (t*x))) stdGaussian := by
  have meas : Measurable (fun x ↦ rotate N t j x^2*logTest y (exp (t*x))) := by
    unfold rotate wave hfun logTest;fun_prop
  apply ((rotated_source N t t j).1.const_mul y).mono' meas.aestronglyMeasurable
  filter_upwards with x
  have q := logTest_bounds hy (exp_pos (t*x)).le
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) q.1)]
  exact (mul_le_mul_of_nonneg_left q.2 (sq_nonneg _)).trans_eq (by ring)

theorem per_orbital {N : ℕ} (t : ℝ) {y : ℝ} (hy : 0≤y) (j : Fin N) :
    0≤logTest y (eig N t j)-(∫ x,rotate N t j x^2*logTest y (exp (t*x)) ∂stdGaussian) ∧
    logTest y (eig N t j)-(∫ x,rotate N t j x^2*logTest y (exp (t*x)) ∂stdGaussian)≤
      y^2*cost N t j := by
  let a := eig N t j
  let w := fun x : ℝ ↦ rotate N t j x^2
  let c := y/(1+y*a)
  let L := fun x : ℝ ↦ w x*logTest y (exp (t*x))
  let Z := fun x : ℝ ↦ w x*(exp (t*x)-a)^2
  let G := fun x : ℝ ↦ (w x*(logTest y a-c*a)+(w x*exp (t*x))*c)-L x
  have iw : Integrable w stdGaussian := (mass_one N t j).1
  have ie : Integrable (fun x ↦ w x*exp (t*x)) stdGaussian := (rotated_source N t t j).1
  have il : Integrable L stdGaussian := rotated_log_int N t hy j
  have iz : Integrable Z stdGaussian := by
    have e (x : ℝ) : Z x=w x*exp (2*t*x) -(w x*exp (t*x))*(2*a)+w x*a^2 := by
      rw [show exp (2*t*x)=exp (t*x)^2 by rw [←exp_natCast_mul];push_cast;ring_nf]
      unfold Z;ring
    simp only [show Z=fun x ↦ w x*exp (2*t*x) -(w x*exp (t*x))*(2*a)+w x*a^2 from funext e]
    exact (((rotated_source N t (2*t) j).1).sub (ie.mul_const _)).add (iw.mul_const _)
  have ia : Integrable (fun x ↦ w x*(logTest y a-c*a)+(w x*exp (t*x))*c) stdGaussian :=
    (iw.mul_const _).add (ie.mul_const _)
  have ig : Integrable G stdGaussian := ia.sub il
  have g (x : ℝ) : 0≤G x ∧ G x≤y^2*Z x := by
    have h := tangent_gap hy (eig_nonneg N t j) (exp_pos (t*x)).le
    have w0 : 0≤w x := sq_nonneg _
    have e : G x=w x*(logTest y a+c*(exp (t*x)-a)-logTest y (exp (t*x))) := by unfold G L;ring
    rw [e]
    exact ⟨mul_nonneg w0 h.1,(mul_le_mul_of_nonneg_left h.2 w0).trans_eq (by unfold Z;ring)⟩
  have upper := integral_mono ig (iz.const_mul (y^2)) (fun x ↦ (g x).2)
  have lower := integral_nonneg (μ:=stdGaussian) (fun x ↦ (g x).1)
  have val : (∫ x,G x ∂stdGaussian) = logTest y a-(∫ x,L x ∂stdGaussian) := by
    unfold G
    rw [integral_sub ia il,integral_add (iw.mul_const _) (ie.mul_const _),integral_mul_const,integral_mul_const]
    change  (∫ x, rotate N t j x^2 ∂stdGaussian)*_ + (∫ x, rotate N t j x^2*exp (t*x) ∂stdGaussian)*_ - _ = _
    rw [(mass_one ..).2,actual_mean];change _+a*c-_= _;ring
  rw [val] at lower upper
  rw [integral_const_mul] at upper;exact ⟨lower,upper⟩

theorem annealed_sum (N : ℕ) (t : ℝ) {y : ℝ} (hy : 0≤y) :
    annealed N t y=∑ j,logTest y (eig N t j) := by
  rw [annealed,determinant_generating,←Polynomial.coe_evalRingHom,RingHom.map_det]
  have M : Matrix.map (1+(Polynomial.X:ℝ[X]) • (occupied N t).map Polynomial.C)
      (Polynomial.evalRingHom y) = 1+y • occupied N t := by
    ext i j;by_cases eq : i=j <;> simp [Matrix.one_apply,eq] <;> ring
  change log ((1+(Polynomial.X:ℝ[X]) • (occupied N t).map Polynomial.C).map (Polynomial.evalRingHom y)).det=_
  rw [M,det_fugacity,Real.log_prod]
  · rfl
  · intro j _;exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hy (eig_nonneg ..))).ne'

theorem annealed_gap {N : ℕ} (hN : 0<N) (t : ℝ) {y : ℝ} (hy : 0≤y) :
    0≤annealed N t y-linear N t y ∧ annealed N t y-linear N t y≤y^2*connected N t t := by
  rw [annealed_sum N t hy,linear,←Finset.sum_sub_distrib]
  exact ⟨sum_nonneg (fun j _ ↦ (per_orbital t hy j).1),
    (sum_le_sum (fun j _ ↦ (per_orbital t hy j).2)).trans_eq (by rw [←Finset.mul_sum,sum_cost hN])⟩

theorem annealed_planar_gap {N : ℕ} (hN : 0<N) {u y : ℝ} (hu : 0≤u) (hy : 0≤y) :
    0≤(annealed N (sqrt (u/N)) y-linear N (sqrt (u/N)) y)/N ∧
    (annealed N (sqrt (u/N)) y-linear N (sqrt (u/N)) y)/N≤y^2*(4*u*exp (6*u))/N := by
  have q := annealed_gap hN (sqrt (u/N)) hy
  exact ⟨div_nonneg q.1 (Nat.cast_nonneg _),div_le_div_of_nonneg_right
    (q.2.trans (mul_le_mul_of_nonneg_left (connected_planar_bound hu hN) (sq_nonneg _))) (Nat.cast_nonneg _)⟩

#print axioms annealed_planar_gap
end AdS5CFT4.Localization.FermiSpectrum
