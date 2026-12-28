import AdS5CFT4.SUSY.DISOpeNullJet
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
/-! Literal iterated derivatives of the actual scalar Fourier read in
the selected null polarization chart. An explicit nonzero Euclidean
complex-null direction is exhibited; the all-order jet family is
identified with the genuine derivative operator, on its regular patch. -/
noncomputable section
namespace AdS5CFT4.SUSY.DIS
open Real Complex Filter Set
open scoped Topology

def selectedNull:Fin 4→ℂ:=![1,Complex.I,0,0]
def selectedMomentum(u v w:ℝ):Fin 4→ℂ:=![u,0,v,w]

theorem actual_selected_null_geometry(u v w:ℝ):
    quadraticBilinear selectedNull selectedNull=0 ∧
    quadraticBilinear (selectedMomentum u v w) selectedNull=(u:ℂ) ∧
    quadraticBilinear (selectedMomentum u v w) (selectedMomentum u v w)=(u^2+v^2+w^2:ℝ):=by
  unfold selectedNull selectedMomentum quadraticBilinear
  simp [Fin.sum_univ_succ,Complex.I_sq]
  push_cast
  ring

theorem actual_nullOPE_iterated(a Q d:ℝ)(n:ℕ)(t:ℝ)(P:0<Q+2*d*t):
    iteratedDeriv n (fun z:ℝ=>scalarOPEFourier a (Q+2*d*z)) t=nullOPEJet a Q d n t:=by
  induction n generalizing t with
  | zero=>simpa using (actual_nullOPEJet_zero a Q d t P).symm
  | succ n ih=>
    rw [iteratedDeriv_succ]
    have A:ContinuousAt (fun z:ℝ=>Q+2*d*z) t:=by fun_prop
    have B:∀ᶠ z:ℝ in 𝓝 t,0<Q+2*d*z:=A.tendsto.eventually (Ioi_mem_nhds P)
    have E:iteratedDeriv n (fun z:ℝ=>scalarOPEFourier a (Q+2*d*z))=ᶠ[𝓝 t] nullOPEJet a Q d n:=
      B.mono fun z hz=>ih z hz
    rw [E.deriv_eq,(actual_nullOPEJet_step a Q d t n P).deriv]

/-- The original spacelike virtuality and Bjorken ratio in the leading
trace-free even-spin OPE Fourier component, including arbitrary spin. -/
theorem actual_Bjorken_iterated_read(tau Q x:ℝ)(n:ℕ)(N:Even n)(Q0:0<Q)(X:0<x):
    iteratedDeriv n (fun t:ℝ=>scalarOPEFourier (2-tau/2) (Q+2*(Q/(2*x))*t)) 0=
      tensorOPECoeff (2-tau/2) n*x⁻¹^n*Q^(-tau/2):=by
  rw [actual_nullOPE_iterated _ _ _ _ _ (by simpa using Q0),actual_Bjorken_twist_two_external _ _ _ _ N Q0 X]

#print axioms actual_selected_null_geometry
#print axioms actual_nullOPE_iterated
#print axioms actual_Bjorken_iterated_read
end AdS5CFT4.SUSY.DIS
