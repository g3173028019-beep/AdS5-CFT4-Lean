import AdS5CFT4.Gauge.HotShearGeometry
import AdS5CFT4.Gauge.HotShearFlux
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Lorentzian five-dimensional shear action and its EF momentum

The fibre Ricci trace does not change. In the base Ricci contraction the
derivative terms cancel: Γᵃ_bc for two base inputs and Γᵃ_ba traced over a
are exactly unchanged for all fields. Only ΓΓ changes, yielding the full
two-coordinate kinetic density with its cross term. -/
noncomputable section
namespace AdS5CFT4.Gauge.HotShear
open AdS5CFT4.Moduli.Black
open Ix Real Matrix
open scoped BigOperators

def unshape (P : Jet) : Jet := ⟨P.r,P.L,P.F,P.F',0,0,0,0,0⟩
def base (a : Fin 2) : Ix := if a=0 then v else r

theorem fixed_base (P : Jet) (hL : 0<P.L) (hr : 0<P.r) (a b : Fin 2) (i : Ix) :
    connection P i (base a) (base b)=connection (unshape P) i (base a) (base b) := by
  rw [connection_expansion P hL hr,connection_expansion (unshape P) hL hr]
  fin_cases a <;> fin_cases b <;> cases i <;> rfl

theorem trace_connection (P : Jet) (hL : 0<P.L) (hr : 0<P.r) (i : Ix) :
    (sum5 fun j => connection P j i j) = if i=r then 3/P.r else 0 := by
  simp only [connection_expansion P hL hr]
  cases i <;> norm_num [sum5,symb,Fin.sum_univ_three,uv,ur,σ] <;> ring

def lastGamma (P : Jet) (a b : Ix) := sum5 fun i => sum5 fun j =>
  connection P j a i*connection P i b j

theorem base_quadratic (P : Jet) (hL : 0<P.L) (hr : 0<P.r) (a b : Fin 2) :
    -(lastGamma P (base a) (base b)-lastGamma (unshape P) (base a) (base b)) =
    -(if a=0 then P.v1 else P.r1)*(if b=0 then P.v1 else P.r1)/2 := by
  unfold lastGamma
  simp only [connection_expansion P hL hr,connection_expansion (unshape P) hL hr]
  fin_cases a <;> fin_cases b <;> norm_num [base,sum5,symb,Fin.sum_univ_three,uv,ur,σ,unshape] <;> ring

theorem fibre_trace_fixed (P : Jet) (hL : 0<P.L) (hr : 0<P.r) :
    (∑ i : Fin 3, fibreRic P i)=(∑ i : Fin 3, fibreRic (unshape P) i) := by
  simp only [fibre_ricci P hL hr,fibre_ricci (unshape P) hL hr]
  norm_num [Fin.sum_univ_three,uv,ur,uvr,urr,σ,unshape]; ring

/-- The unchanged derivative and first ΓΓ terms in the base Ricci cancel
by fixed_base and trace_connection; the last contraction appears negatively.
Inverse EF base indices give 2*vr+F*rr (no vv contribution). -/
def scalarChange (P : Jet) :=
  -2*(lastGamma P v r-lastGamma (unshape P) v r) -
  P.F*(lastGamma P r r-lastGamma (unshape P) r r) +
  ((∑ i : Fin 3, fibreRic P i)-(∑ i : Fin 3, fibreRic (unshape P) i))

theorem scalar_change (P : Jet) (hL : 0<P.L) (hr : 0<P.r) :
    scalarChange P = -(2*P.v1*P.r1+P.F*P.r1^2)/2 := by
  have vr := base_quadratic P hL hr 0 1
  have rr := base_quadratic P hL hr 1 1
  norm_num [base] at vr rr
  rw [scalarChange,fibre_trace_fixed _ hL hr,sub_self,add_zero]
  linear_combination 2*vr+P.F*rr

def metricBlock (P : Jet) : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks !![-P.F,1;1,0] 0 0 (Matrix.diagonal (spaceG P))

theorem volume_det (P : Jet) (hL : 0<P.L) (hr : 0<P.r) :
    √(-((metricBlock P).det))=area P.L P.r := by
  simp only [metricBlock,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fin_two_of,Matrix.det_diagonal,
    Fin.prod_univ_succ,spaceG,σ]
  norm_num [Real.exp_neg]
  rw [show (P.r/P.L)^2*Real.exp P.φ*((P.r/P.L)^2*(Real.exp P.φ)⁻¹*((P.r/P.L)^2)) =
    ((P.r/P.L)^3)^2 by field_simp,Real.sqrt_sq (by positivity)]
  rfl

def lorentzDensity (G : ℝ) (P : Jet) :=
  √(-((metricBlock P).det))/(16*π*G)*scalarChange P

/-- The retarded sign uses minus the radial derivative of the Lorentz action,
with e^(−iωv); this yields the two real rows piRe and piIm. -/
theorem physical_momentum (G : ℝ) (P : Jet) (hL : 0<P.L) (hr : 0<P.r) (a : ℝ) :
    -deriv (fun p => lorentzDensity G {P with r1:=p}) a =
      area P.L P.r/(16*π*G)*(P.F*a+P.v1) := by
  have eq : (fun p => lorentzDensity G {P with r1:=p}) =
      fun p => area P.L P.r/(16*π*G)*(-(2*P.v1*p+P.F*p^2)/2) := by
    funext p; exact congrArg₂ (·*·) (congrArg (·/(16*π*G)) (volume_det _ hL hr)) (scalar_change _ hL hr)
  rw [eq]
  have d := (((((hasDerivAt_id a).const_mul (2*P.v1)).fun_add
    ((hasDerivAt_pow 2 a).const_mul P.F)).neg.div_const 2).const_mul (area P.L P.r/(16*π*G))).deriv
  simp only [Pi.neg_apply,id_eq] at d
  rw [d]; norm_num; ring

#print axioms physical_momentum
end AdS5CFT4.Gauge.HotShear
