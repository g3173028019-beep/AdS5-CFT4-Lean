import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv

/-! A genuine finite-dimensional spectral packet along a
real marginal coupling parameter. Coordinates are in a
fixed orthonormal physical eigenbasis at t=0. The first
jets are derivatives in a neighborhood, not formal
Taylor data. No existence of such a differentiable
invariant finite packet in the complete SYM Hilbert
space is asserted. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpectral
open Complex Filter Finset
open scoped Topology

variable {I:Type*} [Fintype I] [DecidableEq I]
structure SpectralPath(I:Type*)[Fintype I] where
  H : ℝ→I→I→ℂ
  H1 : ℝ→I→I→ℂ
  H2 : I→I→ℂ
  v : ℝ→I→ℂ
  v1 : ℝ→I→ℂ
  v2 : I→ℂ
  e : ℝ→ℂ
  e1 : ℝ→ℂ
  e2 : ℂ
  H_first : ∀ᶠ t in 𝓝 0, ∀ i j, HasDerivAt (fun x=>H x i j) (H1 t i j) t
  v_first : ∀ᶠ t in 𝓝 0, ∀ i, HasDerivAt (fun x=>v x i) (v1 t i) t
  e_first : ∀ᶠ t in 𝓝 0, HasDerivAt e (e1 t) t
  H_second : ∀ i j, HasDerivAt (fun x=>H1 x i j) (H2 i j) 0
  v_second : ∀ i, HasDerivAt (fun x=>v1 x i) (v2 i) 0
  e_second : HasDerivAt e1 e2 0
  eigen : ∀ᶠ t in 𝓝 0, ∀ i, (∑j,H t i j*v t j)=e t*v t i
  hermitian : ∀ᶠ t in 𝓝 0, ∀ i j,H t i j=star (H t j i)

def firstL(P:SpectralPath I)(t:ℝ)(i:I):ℂ:=
  ∑j,(P.H1 t i j*P.v t j+P.H t i j*P.v1 t j)
def firstR(P:SpectralPath I)(t:ℝ)(i:I):ℂ:=
  P.e1 t*P.v t i+P.e t*P.v1 t i

theorem actual_first_equation(P:SpectralPath I):
    ∀ᶠ t in 𝓝 0, ∀ i,firstL P t i=firstR P t i:=by
  filter_upwards [P.H_first,P.v_first,P.e_first,P.eigen.eventually_nhds] with t A B C D
  intro i
  have E:HasDerivAt (fun x=>∑j,P.H x i j*P.v x j) (firstL P t i) t:=by
    unfold firstL
    have T:=HasDerivAt.sum (u:=univ) (A:=fun j x=>P.H x i j*P.v x j)
      (fun j _=> (A i j).mul (B j))
    convert T using 1
    funext x
    simp only [Finset.sum_apply]
  have R:HasDerivAt (fun x=>P.e x*P.v x i) (firstR P t i) t:=C.mul (B i)
  exact E.unique (R.congr_of_eventuallyEq (D.mono fun x h=>h i))

def secondL(P:SpectralPath I)(i:I):ℂ:=
  ∑j,(P.H2 i j*P.v 0 j+2*P.H1 0 i j*P.v1 0 j+P.H 0 i j*P.v2 j)
def secondR(P:SpectralPath I)(i:I):ℂ:=
  P.e2*P.v 0 i+2*P.e1 0*P.v1 0 i+P.e 0*P.v2 i

theorem actual_second_equation(P:SpectralPath I)(i:I):
    secondL P i=secondR P i:=by
  have A:=P.H_first.self_of_nhds
  have B:=P.v_first.self_of_nhds
  have C:=P.e_first.self_of_nhds
  have E:HasDerivAt (fun t=>firstL P t i) (secondL P i) 0:=by
    unfold firstL secondL
    have T(j:I):HasDerivAt (fun t=>P.H1 t i j*P.v t j+P.H t i j*P.v1 t j)
        (P.H2 i j*P.v 0 j+2*P.H1 0 i j*P.v1 0 j+P.H 0 i j*P.v2 j) 0:=by
      convert ((P.H_second i j).mul (B j)).add ((A i j).mul (P.v_second j)) using 1
      ring
    have S:=HasDerivAt.sum (u:=univ) (fun j _=>T j)
    convert S using 1
    funext x
    simp only [Finset.sum_apply]
  have R:HasDerivAt (fun t=>firstR P t i) (secondR P i) 0:=by
    unfold firstR secondR
    convert (P.e_second.mul (B i)).add (C.mul (P.v_second i)) using 1
    ring
  exact E.unique (R.congr_of_eventuallyEq ((actual_first_equation P).mono fun t h=>h i))

theorem actual_H1_hermitian(P:SpectralPath I)(i j:I):
    P.H1 0 i j=star (P.H1 0 j i):=by
  have A:=P.H_first.self_of_nhds
  have C:HasDerivAt (fun t=>star (P.H t j i)) (star (P.H1 0 j i)) 0:=by
    exact (Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt 0 (A j i)
  exact (A i j).unique (C.congr_of_eventuallyEq (P.hermitian.mono fun t h=>h i j))

#print axioms actual_first_equation
#print axioms actual_second_equation
#print axioms actual_H1_hermitian
end AdS5CFT4.SUSY.MarginalSpectral
