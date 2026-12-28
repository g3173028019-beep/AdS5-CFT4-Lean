import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The five-dimensional Einstein shear kinetic term from the Ricci tensor

In Euclidean coordinates (t,x₁,x₂,u,z), take the diagonal chart
g=(L/z)² diag(1,exp φ,exp(−φ),1,1), φ=φ(t,u,z). To first order a rotation
by 45° in (x₁,x₂) turns its two opposite diagonal entries into a single
off-diagonal shear h₁₂=h₂₁ of the same size. Its determinant is independent
of φ. The scalar curvature, anisotropy equation and the coefficient in the
classical Einstein action are derived from the actual coordinate contraction.
We do not claim the other Einstein components vanish for an arbitrary finite
φ; backreaction starts quadratically. This is local and Euclidean.

The Christoffel/derivative contraction approach is shared with the 4/3
`GravitonCurvature` method, not its 4d field equations or regular solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearGeometry
open scoped BigOperators
abbrev I := Fin 5

/-- b=eᵠ, w=∂z log(L/z), v=∂²z log(L/z). Only diagonal second
partials enter scalar curvature and diagonal Ricci components. -/
structure Jet where
  b : ℝ
  w : ℝ
  v : ℝ
  pt : ℝ
  pu : ℝ
  pz : ℝ
  ptt : ℝ
  puu : ℝ
  pzz : ℝ

def sgn : I → ℝ := ![0,1,-1,0,0]
def rel (P : Jet) : I → ℝ := ![1,P.b,P.b⁻¹,1,1]
def ph (P : Jet) : I → ℝ := ![P.pt,0,0,P.pu,P.pz]
def hh (P : Jet) : I → ℝ := ![P.ptt,0,0,P.puu,P.pzz]
/-- ∂ₖ log sqrt(gᵢᵢ), and its second k derivative. -/
def D (P : Jet) (k i : I) := (if k=4 then P.w else 0) + sgn i*ph P k/2
def DD (P : Jet) (k i : I) := (if k=4 then P.v else 0) + sgn i*hh P k/2

/-- Standard coordinate Levi-Civita expression for diagonal metric, upper i. -/
def gamma (P : Jet) (i j k : I) : ℝ :=
  (if i=k then D P j i else 0) + (if i=j then D P k i else 0) -
    (if j=k then (rel P j/rel P i)*D P i j else 0)

/-- ∂ᵢΓⁱⱼⱼ, calculated using the derivative of gⱼⱼ/gᵢᵢ. -/
def dGammaDiag (P : Jet) (i j : I) : ℝ :=
  (if i=j then 2*DD P i i else 0) -
    (rel P j/rel P i)*(DD P i j + 2*(D P i j-D P i i)*D P i j)

/-- Quotient rule directly links the coordinate expression above with actual
one-variable metric jets. This assumes first/second derivatives, not Ricci. -/
theorem ratio_term_has {x : ℝ} {gi gj q : ℝ→ℝ} {Ai Aj A'j : ℝ}
    (hi : HasDerivAt gi (2*gi x*Ai) x) (hj : HasDerivAt gj (2*gj x*Aj) x)
    (hq : HasDerivAt q A'j x) (qq : q x=Aj) (nz : gi x≠0) :
    HasDerivAt (fun u => (gj u/gi u)*q u)
      ((gj x/gi x)*(A'j+2*(Aj-Ai)*Aj)) x := by
  apply ((hj.fun_div hi nz).fun_mul hq).congr_deriv
  rw [qq]; field_simp [nz]; ring

/-- Ordinary diagonal Ricci ∂ᵢΓⁱⱼⱼ−∂ⱼΓⁱⱼᵢ+ΓΓ−ΓΓ, divided by
gⱼⱼ/(L/z)². In the middle derivative Γⁱⱼᵢ=∂ⱼlog sqrt(gᵢᵢ). -/
def ric (P : Jet) (j : I) := (1/rel P j)*(
  (∑ i : I, (dGammaDiag P i j - DD P j i)) +
  ∑ i : I, ∑ k : I, (gamma P i j j*gamma P k i k-gamma P k j i*gamma P i j k))

/-- Full diagonal components, not the trace guessed from a reduced scalar action. -/
theorem diag_ric (P : Jet) (bpos : 0<P.b) (j : I) :
    ric P j = ![-P.pt^2/2-P.v-3*P.w^2,
      -(P.ptt+P.puu+P.pzz+3*P.w*P.pz)/2-P.v-3*P.w^2,
      (P.ptt+P.puu+P.pzz+3*P.w*P.pz)/2-P.v-3*P.w^2,
      -P.pu^2/2-P.v-3*P.w^2,-P.pz^2/2-4*P.v] j := by
  fin_cases j <;> norm_num [ric,gamma,dGammaDiag,D,DD,rel,sgn,hh,ph,Fin.sum_univ_succ]
    <;> field_simp [bpos.ne'] <;> ring

def gradSq (P : Jet) := P.pt^2+P.pu^2+P.pz^2

theorem full_scalar_trace (P : Jet) (hb : 0<P.b) :
    (∑ j : I, ric P j) = -8*P.v-12*P.w^2-gradSq P/2 := by
  simp only [diag_ric P hb,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  unfold gradSq; ring

theorem anisotropic_einstein (P : Jet) (hb : 0<P.b) {z : ℝ} (hz : 0<z) (hw : P.w = -1/z) :
    ric P 1 - ric P 2 = -(P.ptt+P.puu+P.pzz-3/z*P.pz) := by
  rw [diag_ric _ hb,diag_ric _ hb,hw]; norm_num; ring

/-- Euclidean Einstein action density with R+12/L²; the φ-independent
volume and background subtraction are explicit. The cosmological term
cancels, and this fixed-determinant deformation adds no GHY trace variation. -/
def actionDensity (L G z : ℝ) (P : Jet) :=
  -((L/z)^5)/(16*Real.pi*G)*((z/L)^2*(∑ j : I, ric P j)+12/L^2)

theorem quadratic_density {L G z : ℝ} (hL : 0<L) (hg : 0<G) (hz : 0<z)
    (P : Jet) (hb : 0<P.b) (hw : P.w = -1/z) (hv : P.v = 1/z^2) :
    actionDensity L G z P - (-((L/z)^5)/(16*Real.pi*G)*(-8/L^2)) =
      L^3/(32*Real.pi*G)*gradSq P/z^3 := by
  rw [actionDensity,full_scalar_trace _ hb,hw,hv]
  field_simp [hL.ne',hg.ne',hz.ne',Real.pi_ne_zero]; ring

#print axioms diag_ric
#print axioms quadratic_density
end AdS5CFT4.Gauge.ShearGeometry
