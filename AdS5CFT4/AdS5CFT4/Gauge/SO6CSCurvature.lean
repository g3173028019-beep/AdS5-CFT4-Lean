import AdS5CFT4.Gauge.SO6CSAlternation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! Non-Abelian chiral 4×4 matrix connection, with the gauge coupling
absorbed in A. No commutation of gauge components is imposed. The actual
curvature F=dA+A∧A and its first coordinate derivative are used in the
Chern–Simons variation. These local identities hold before imposing the
anti-Hermitian traceless source slice. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS
open Matrix
open scoped BigOperators
abbrev Mat:=Matrix (Fin 4) (Fin 4) ℂ
abbrev One:=Ix→Mat
abbrev Two:=Ix→Ix→Mat
abbrev Three:=Ix→Ix→Ix→Mat

def comm(X Y:Mat):Mat:=X*Y-Y*X
def F(A:One)(P:Two)(i j:Ix):Mat:=P i j-P j i+comm (A i) (A j)
def dF(A:One)(P:Two)(Q:Three)(i j k:Ix):Mat:=
  Q i j k-Q i k j+comm (P i j) (A k)+comm (A j) (P i k)
def DF(A:One)(P:Two)(Q:Three)(i j k:Ix):Mat:=
  dF A P Q i j k+comm (A i) (F A P j k)
theorem F_skew (A:One)(P:Two)(i j:Ix):F A P j i= -F A P i j:=by
  unfold F comm;noncomm_ring
theorem actual_Bianchi(A:One)(P:Two)(Q:Three)
    (sym:∀i j k,Q i j k=Q j i k)(i j k:Ix):
    DF A P Q i j k+DF A P Q j k i+DF A P Q k i j=0:=by
  unfold DF dF F comm
  rw [sym j k i,sym k i j,sym i j k]
  noncomm_ring

abbrev Jet(A:ℝ→Mat)(D:Mat)(t:ℝ):Prop:=∀i j,HasDerivAt (fun s=>A s i j) (D i j) t
theorem jet_mul {A B:ℝ→Mat}{dA dB:Mat}{t:ℝ}
    (hA:Jet A dA t)(hB:Jet B dB t):
    Jet (fun s=>A s*B s) (dA*B t+A t*dB) t:=by
  intro i j
  have H:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>(hA i k).fun_mul (hB k j))
  simpa only [Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib] using H
theorem jet_sub {A B:ℝ→Mat}{dA dB:Mat}{t:ℝ}
    (hA:Jet A dA t)(hB:Jet B dB t):
    Jet (fun s=>A s-B s) (dA-dB) t:=fun i j=>(hA i j).sub (hB i j)
theorem jet_add {A B:ℝ→Mat}{dA dB:Mat}{t:ℝ}
    (hA:Jet A dA t)(hB:Jet B dB t):
    Jet (fun s=>A s+B s) (dA+dB) t:=fun i j=>(hA i j).add (hB i j)

theorem actual_dF {A:ℝ→One}{P:ℝ→Two}{Q:Three}{t:ℝ}{i:Ix}
    (hA:∀j,Jet (fun s=>A s j) (P t i j) t)
    (hP:∀j k,Jet (fun s=>P s j k) (Q i j k) t)
    (j k:Ix):Jet (fun s=>F (A s) (P s) j k) (dF (A t) (P t) Q i j k) t:=by
  unfold F comm dF
  have H:=jet_add (jet_sub (hP j k) (hP k j))
    (jet_sub (jet_mul (hA j) (hA k)) (jet_mul (hA k) (hA j)))
  have E:(Q i j k-Q i k j)+
      ((P t i j*A t k+A t j*P t i k)-(P t i k*A t j+A t k*P t i j))=
      Q i j k-Q i k j+(P t i j*A t k-A t k*P t i j)+(A t j*P t i k-P t i k*A t j):=by
    noncomm_ring
  rwa [E] at H

/-- Variation of the original connection, rather than treating F
as independent. The derivative is the covariant exterior derivative. -/
def deltaF(A B:One)(R:Two)(i j:Ix):Mat:=
  R i j-R j i+comm (A i) (B j)-comm (A j) (B i)
theorem actual_deltaF {A:ℝ→One}{P:ℝ→Two}{B:One}{R:Two}{t:ℝ}
    (hA:∀j,Jet (fun s=>A s j) (B j) t)
    (hP:∀j k,Jet (fun s=>P s j k) (R j k) t)
    (j k:Ix):Jet (fun s=>F (A s) (P s) j k) (deltaF (A t) B R j k) t:=by
  unfold F comm deltaF
  have H:=jet_add (jet_sub (hP j k) (hP k j))
    (jet_sub (jet_mul (hA j) (hA k)) (jet_mul (hA k) (hA j)))
  have E:(R j k-R k j)+
      ((B j*A t k+A t j*B k)-(B k*A t j+A t k*B j))=
      R j k-R k j+(A t j*B k-B k*A t j)-(A t k*B j-B j*A t k):=by noncomm_ring
  rwa [E] at H
#print axioms actual_Bianchi
#print axioms actual_dF
#print axioms actual_deltaF
end AdS5CFT4.Gauge.SO6CS
