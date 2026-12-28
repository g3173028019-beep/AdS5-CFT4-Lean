import AdS5CFT4.Perturbative.InstantonCuspRapidity
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Opposite-pair Schwinger parameter chart and genuine radial weights

In source (C.5), the opposite invariant S=x₁₃² multiplies the product
t₁t₃ and T=x₂₄² multiplies t₂t₄, with S,T>0 in the analytic
positive-invariant domain. Each pair uses t₊=r eˣ,t₋=r e⁻ˣ.
Show the actual invertible positive chart, Jacobian and radial
weight. The ordinary source Feynman-parameter coordinate-change
rule is used to write the integral in this chart; we don't reproduce
the dimensionally continued original x₀ Gaussian or a global complex
contour continuation.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.InstantonCusp
open Real Set MeasureTheory Matrix
open scoped Topology

def pairMap (r x : ℝ) : Plane := (r*exp x,r*exp (-x))

theorem pair_product (r x : ℝ) : (pairMap r x).1*(pairMap r x).2=r^2 := by
  unfold pairMap
  calc
    r*exp x*(r*exp (-x))=r^2*exp (x+(-x)) := by rw [exp_add];ring
    _ = _ := by simp

theorem pair_positive {r : ℝ} (hr : 0<r) (x : ℝ) :
    0<(pairMap r x).1 ∧ 0<(pairMap r x).2 := by unfold pairMap;constructor <;>dsimp <;>positivity

theorem pair_inverse {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    ∃ r x,0<r ∧ pairMap r x=(u,v) := by
  let r := sqrt (u*v)
  have R : 0<r:=sqrt_pos_of_pos (mul_pos hu hv)
  let x:=log (u/r)
  refine ⟨r,x,R,?_⟩
  have E : exp x=u/r := exp_log (div_pos hu R)
  have S : r^2=u*v:=sq_sqrt (by positivity)
  apply Prod.ext
  · change r*exp x=u
    rw [E]
    field_simp
  · change r*exp (-x)=v
    rw [exp_neg,E]
    field_simp [R.ne',hu.ne']
    nlinarith

/-- Actual derivative matrix in the (r,x) coordinates. -/
def pairJacobian (r x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![exp x,r*exp x;exp (-x),-r*exp (-x)]

theorem pair_radial_derivative (r x : ℝ) :
    HasDerivAt (fun t=>(pairMap t x).1) (pairJacobian r x 0 0) r ∧
    HasDerivAt (fun t=>(pairMap t x).2) (pairJacobian r x 1 0) r := by
  constructor
  · simpa [pairMap,pairJacobian] using (hasDerivAt_id r).mul_const (exp x)
  · simpa [pairMap,pairJacobian] using (hasDerivAt_id r).mul_const (exp (-x))

theorem pair_angular_derivative (r x : ℝ) :
    HasDerivAt (fun t=>(pairMap r t).1) (pairJacobian r x 0 1) x ∧
    HasDerivAt (fun t=>(pairMap r t).2) (pairJacobian r x 1 1) x := by
  constructor
  · simpa [pairMap,pairJacobian] using (Real.hasDerivAt_exp x).const_mul r
  · have H := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).const_mul r
    simpa [pairMap,pairJacobian,mul_neg,mul_comm,Function.comp_def] using H

theorem pair_jacobian_det (r x : ℝ) : (pairJacobian r x).det= -2*r := by
  simp [pairJacobian,Matrix.det_fin_two]
  have E : exp x*exp (-x)=1 := by rw [←exp_add];simp
  nlinarith [congrArg (fun z=>r*z) E]

theorem pair_jacobian_abs {r : ℝ} (hr : 0<r) (x : ℝ) :
    |(pairJacobian r x).det|=2*r := by rw [pair_jacobian_det];simp [abs_of_pos hr]

def radial (p S r : ℝ) := 2*S^p*r^(2*p-1)*exp (-S*r^2)

theorem pair_weight {p S r : ℝ} (hS : 0<S) (hr : 0<r) (x : ℝ) :
    S^p*((pairMap r x).1)^(p-1)*((pairMap r x).2)^(p-1)*
      exp (-S*((pairMap r x).1*(pairMap r x).2))*
        |(pairJacobian r x).det|=radial p S r := by
  obtain ⟨P,Q⟩:=pair_positive hr x
  rw [show S^p*((pairMap r x).1)^(p-1)*((pairMap r x).2)^(p-1)=
      S^p*(((pairMap r x).1*(pairMap r x).2)^(p-1)) by
      rw [Real.mul_rpow P.le Q.le];ring,
    pair_product,pair_jacobian_abs hr]
  have E : (r^2)^(p-1)=r^(2*p-2) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hr.le]
    congr 1 <;>ring
  rw [E]
  have F : r^(2*p-2)*r=r^(2*p-1) := by
    calc
      _=r^(2*p-2)*r^(1:ℝ) := by rw [Real.rpow_one]
      _=_ := by rw [←Real.rpow_add hr];congr 1 <;>ring
  unfold radial
  calc
    _ = 2*S^p*(r^(2*p-2)*r)*exp (-S*r^2) := by ring
    _ = _ := by rw [F]

theorem radial_mass {p S : ℝ} (hp : 0<p) (hS : 0<S) :
    (∫ r in Ioi (0:ℝ),radial p S r)=Gamma p := by
  unfold radial
  simp_rw [mul_assoc]
  rw [integral_const_mul,integral_const_mul]
  have H := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=2*p-1)
    (by norm_num) (by linarith) hS
  rw [show (2*p-1+1)/2=p by ring,show -(2*p-1+1)/2= -p by ring] at H
  simp only [Real.rpow_two] at H
  rw [H,Real.rpow_neg hS.le]
  field_simp [(Real.rpow_pos_of_pos hS p).ne'] <;>ring

theorem radial_L1 {p S : ℝ} (hp : 0<p) (hS : 0<S) :
    IntegrableOn (radial p S) (Ioi (0:ℝ)) :=
  Integrable.of_integral_ne_zero (by rw [radial_mass hp hS];exact (Real.Gamma_pos_of_pos hp).ne')

theorem radial_nonneg {p S r : ℝ} (hS : 0<S) (hr : 0<r) :
    0≤radial p S r := by unfold radial;positivity

#print axioms pair_inverse
#print axioms pair_angular_derivative
#print axioms pair_weight
#print axioms radial_mass
end AdS5CFT4.Perturbative.InstantonCusp
