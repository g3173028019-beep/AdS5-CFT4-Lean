import AdS5CFT4.Localization.MassPairs
/-! # Joint fourth moment under a common Cartan source shift
This derives the mixed centre/spectral Ward identity using the measured
joint moment generating function, not an independence assumption about
the labelled eigenvalues. -/
open MeasureTheory ProbabilityTheory Real Finset Filter
noncomputable section
namespace AdS5CFT4.Localization.MassShiftJet
open MassLinear MassPairs
def E {N} (h : cartan N) (d : ℕ) := ∫ x,(lin h x)^d ∂weylMeasure N
def g (q x : ℝ) := exp (q*x^2/2)
def shift {N} (h : cartan N) (c : ℝ) : cartan N := fun i ↦h i+c
def quad {N} (h : cartan N) (c : ℝ) := 2*c*(∑i,h i)+N*c^2
theorem gf {N} (h : cartan N) (c : ℝ) : mgf (lin (shift h c)) (weylMeasure N)=
    fun t ↦g (quad h c) t*mgf (lin h) (weylMeasure N) t := by
  funext t;rw [mgf_eq,mgf_eq]
  simp only [shift,mul_add]
  rw [sourceIntegral_common_shift]
  congr 1;unfold g;congr 1;unfold quad;rw [←Finset.mul_sum];ring

theorem g_der (q t : ℝ) : HasDerivAt (g q) (q*t*g q t) t := by
  apply (((((hasDerivAt_id' t).pow 2).const_mul q).div_const 2).exp).congr_deriv
  unfold g;simp only [Pi.pow_apply];ring
theorem gjets (q : ℝ) :
    iteratedDeriv 0 (g q) 0=1 ∧ iteratedDeriv 1 (g q) 0=0 ∧
    iteratedDeriv 2 (g q) 0=q ∧ iteratedDeriv 3 (g q) 0=0 ∧ iteratedDeriv 4 (g q) 0=3*q^2 := by
  let a1 := fun t : ℝ ↦q*t*g q t
  let a2 := fun t : ℝ ↦(q+q^2*t^2)*g q t
  let a3 := fun t : ℝ ↦(3*q^2*t+q^3*t^3)*g q t
  have H1 : deriv (g q)=a1 := funext (fun t ↦(g_der q t).deriv)
  have D1 (t : ℝ) : HasDerivAt a1 (a2 t) t := by
    apply (((hasDerivAt_id' t).const_mul q).fun_mul (g_der q t)).congr_deriv
    unfold a2;ring
  have D2 (t : ℝ) : HasDerivAt a2 (a3 t) t := by
    apply (((((hasDerivAt_id' t).pow 2).const_mul (q^2)).const_add q).fun_mul (g_der q t)).congr_deriv
    unfold a3;simp only [Pi.pow_apply];ring
  have D3 (t : ℝ) : HasDerivAt a3 ((3*q^2+6*q^3*t^2+q^4*t^4)*g q t) t := by
    apply ((((hasDerivAt_id' t).const_mul (3*q^2)).fun_add (((hasDerivAt_id' t).pow 3).const_mul (q^3))).fun_mul (g_der q t)).congr_deriv
    simp only [Pi.pow_apply];ring
  have H2 : deriv a1=a2 := funext (fun t ↦(D1 t).deriv)
  have H3 : deriv a2=a3 := funext (fun t ↦(D2 t).deriv)
  simp only [show 4=3+1 by decide,show 3=2+1 by decide,show 2=1+1 by decide,iteratedDeriv_succ,
    iteratedDeriv_one,iteratedDeriv_zero,H1,H2,H3,(D3 0).deriv]
  simp [a1,a2,a3,g]

theorem mgf_moment {N} (h : cartan N) (d : ℕ) : iteratedDeriv d (mgf (lin h) (weylMeasure N)) 0=E h d :=
  iteratedDeriv_mgf_zero (by rw [expSet];simp) d

theorem four_shift {N} (h : cartan N) (c : ℝ) :
    E (shift h c) 4 = E h 4 + 6*quad h c*E h 2+3*(quad h c)^2*partition N := by
  rw [←mgf_moment,gf,iteratedDeriv_fun_mul (f:=g (quad h c)) (g:=mgf (lin h) (weylMeasure N))
    (by unfold g;fun_prop) ((analyticAt_mgf (by rw [expSet];simp)).contDiffAt)]
  have J := gjets (quad h c)
  have Z : E h 0=partition N := by simp only [E,pow_zero];exact measure_one N
  norm_num [Finset.sum_range_succ,J.1,J.2.1,J.2.2.1,J.2.2.2.1,J.2.2.2.2,mgf_moment,Z,show (4:ℕ).choose 2=6 by decide] <;> ring

theorem shift_lin {N} (h x : cartan N) (c : ℝ) : lin (shift h c) x=lin h x+c*traceX x := by
  simp [shift,lin,add_mul,sum_add_distrib,traceX,Finset.mul_sum]

theorem cubic_integrable {N} (h : cartan N) : Integrable (fun x ↦traceX x*(lin h x)^3) (weylMeasure N) := by
  let v := fun (c : ℝ) (x : cartan N) ↦(lin (shift h c) x)^4
  have i (c : ℝ) : Integrable (v c) (weylMeasure N) := power _ _
  apply (((((i 1).sub (i (-1))).const_mul 8).sub ((i 2).sub (i (-2)))).div_const 48).congr
  filter_upwards with x;dsimp only [v,Pi.sub_apply];simp only [shift_lin];ring

/-- Centre Gaussian IBP, tested on every cubic of a linear observable.
The four finite polarization evaluations are an exact algebraic extraction,
not a finite-rank sample. -/
theorem cubic {N} (h : cartan N) :
    ∫ x,traceX x*(lin h x)^3 ∂weylMeasure N=3*(∑ i,h i)*E h 2 := by
  let v := fun (c : ℝ) (x : cartan N) ↦(lin (shift h c) x)^4
  have i (c : ℝ) : Integrable (v c) (weylMeasure N) := power _ _
  have id (x : cartan N) : traceX x*(lin h x)^3=
      (8*(v 1 x-v (-1) x)-(v 2 x-v (-2) x))/48 := by simp only [v,shift_lin];ring
  have A : Integrable (fun x ↦8*(v 1 x-v (-1) x)) (weylMeasure N) := ((i 1).sub (i (-1))).const_mul 8
  have B : Integrable (fun x ↦v 2 x-v (-2) x) (weylMeasure N) := (i 2).sub (i (-2))
  simp_rw [id]
  rw [integral_div,integral_sub A B,
    integral_const_mul,integral_sub (i 1) (i (-1)),integral_sub (i 2) (i (-2))]
  change (8*(E (shift h 1) 4-E (shift h (-1)) 4)-(E (shift h 2) 4-E (shift h (-2)) 4))/48=_
  simp_rw [four_shift];unfold quad;ring
#print axioms four_shift
#print axioms cubic
end AdS5CFT4.Localization.MassShiftJet
