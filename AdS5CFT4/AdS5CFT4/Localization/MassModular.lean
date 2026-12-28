import AdS5CFT4.Localization.MassCoupling
/-! # Modular zero-mode Laplacian of the actual sphere response
At θ-independent zero instanton number y=Im τ=4π/g², the hyperbolic
Laplacian is y²∂²_y; s=g/(4π)=1/√(4πy). No derivative of a
weak-coupling error estimate is taken. -/
open MeasureTheory Filter Real Finset Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.MassModular
open MassCoupling MassPerturbation MassPairs MassHessian MassAction

def rho (y : ℝ) := 1/(sqrt (4*π)*sqrt y)
theorem rho_d {y : ℝ} (hy : 0<y) : HasDerivAt rho (-rho y/(2*y)) y := by
  have Q := Real.sqrt_pos.mpr hy
  have V : 0<sqrt (4*π) := by positivity
  convert (((Real.hasDerivAt_sqrt hy.ne').const_mul (sqrt (4*π))).inv (mul_pos V Q).ne') using 1
  · funext z;simp [rho,one_div]
  · unfold rho;field_simp;nlinarith only [Real.sq_sqrt hy.le]
theorem rho_d2 {y : ℝ} (hy : 0<y) : HasDerivAt (fun z ↦ -rho z/(2*z)) (3*rho y/(4*y^2)) y := by
  apply ((rho_d hy).neg.fun_div ((hasDerivAt_id' y).const_mul 2) (by change 2*y≠0;positivity)).congr_deriv
  simp only [Pi.neg_apply];field_simp;ring

theorem radial (f f1 f2 : ℝ→ℝ) (d0 : ∀ x,HasDerivAt f (f1 x) x)
    (d1 : ∀ x,HasDerivAt f1 (f2 x) x) {y : ℝ} (hy : 0<y) :
    y^2/4 * deriv (deriv (fun u ↦ f (rho u))) y=(rho y^2*f2 (rho y)+3*rho y*f1 (rho y))/16 := by
  have E : deriv (fun u ↦f (rho u)) =ᶠ[𝓝 y] (fun u ↦f1 (rho u)*(-rho u/(2*u))) := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact ((d0 (rho z)).comp z (rho_d hz)).deriv
  have D := ((d1 (rho y)).comp y (rho_d hy)).fun_mul (rho_d2 hy)
  have F := D.deriv
  simp only [Function.comp_apply] at F
  rw [E.deriv_eq,F];field_simp;ring

def X {N} (i j : Fin N) (x : cartan N) := x i-x j
def W (N : ℕ) (f : (cartan N → ℝ) → ℝ → ℝ) (s : ℝ) := (∑ i,∑ j,f (X i j) s)/partition N
def G (N : ℕ) (s : ℝ) := W N (sourceJ (weylMeasure N)) s
theorem raw (N : ℕ) : response N = W N (source (weylMeasure N)) := by
  funext s
  unfold W response MassAction.insert
  rw [integral_finsetSum _ (fun i _ ↦integrable_finsetSum _ (fun j _ ↦int_kernel i j s))]
  simp_rw [integral_finsetSum _ (fun j _ ↦int_kernel _ j s)]
  rfl

theorem operator (N : ℕ) {y : ℝ} (hy : 0<y) :
    y^2/4*deriv (deriv (fun u ↦ deriv (deriv (fun m ↦log (Z N (rho u) m))) 0)) y=G N (rho y) := by
  let μ := weylMeasure N
  have d (i j : Fin N) := source_d μ (X i j) (by unfold X;fun_prop) (int_gap i j 2)
  have e (i j : Fin N) := source1_d μ (X i j) (by unfold X;fun_prop) (int_gap i j 2)
  have D (s : ℝ) : HasDerivAt (W N (source μ)) (W N (source1 μ) s) s :=
    (HasDerivAt.fun_sum (u:=univ) (fun i _ ↦HasDerivAt.fun_sum (u:=univ) (fun j _ ↦d i j s))).div_const _
  have E (s : ℝ) : HasDerivAt (W N (source1 μ)) (W N (source2 μ) s) s :=
    (HasDerivAt.fun_sum (u:=univ) (fun i _ ↦HasDerivAt.fun_sum (u:=univ) (fun j _ ↦e i j s))).div_const _
  simp only [log_mass_hessian,raw]
  rw [radial _ _ _ D E hy]
  let s := rho y
  have H (i j : Fin N) := measured μ (X i j) (by unfold X;fun_prop) (int_gap i j 2) (s:=s)
  change (s^2*W N (source2 μ) s+3*s*W N (source1 μ) s)/16=W N (sourceJ μ) s
  unfold W
  simp_rw [←H]
  simp only [←Finset.sum_div, sum_add_distrib,←Finset.mul_sum]
  ring
#print axioms operator
end AdS5CFT4.Localization.MassModular
