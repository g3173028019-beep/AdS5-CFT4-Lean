import AdS5CFT4.Perturbative.QSCHahnTwoLoopPhysical
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! # Explicit recursive arbitrary-even-spin next-order spectral readout
Use the actual lowerSolve recursion, not Classical.choose. Its physical
polynomials have actual complex derivatives; the source (2.8) through
g⁴ yields a finite arithmetic expression at u=±i/2 for every positive
even S. Equality of this general expression with the closed two-loop
harmonic-sum formula is not asserted here. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial

def nloPoly(M:ℕ):Polynomial ℂ:=
  lowerSolve (2*M) (2*M-1) (sourceP (2*M) (halfGamma (2*M)))

theorem nlo_spec {M:ℕ}(H:0<M):
    (nloPoly M).natDegree≤2*M-2∧∀x:ℂ,
    shiftOp (2*M) (nloPoly M) x=sourceF (2*M) (halfGamma (2*M)) x:=by
  have M0:0<2*M:=by omega
  have Lt:2*M-1<2*M:=by omega
  obtain ⟨G,L⟩:=lowerSolve_valid (2*M) (2*M-1) Lt
    (sourceP (2*M) (halfGamma (2*M))) (source_degree M0 _)
  change (nloPoly M).natDegree≤2*M-1 at G
  have E:∀x:ℂ,shiftOp (2*M) (nloPoly M) x=sourceF (2*M) (halfGamma (2*M)) x:=by
    intro x
    unfold nloPoly
    rw [L,source_eval]
  exact ⟨parity_degree H (G.trans_lt Lt) (reflect_solution M _ (G.trans_lt Lt) E),E⟩

def rapidityPoly(p:Polynomial ℂ):Polynomial ℂ:=p.comp (C (1/2)-C I*X)
def physP0(M:ℕ):Polynomial ℂ:=rapidityPoly (fPoly (2*M))
def physP1(M:ℕ):Polynomial ℂ:=rapidityPoly (nloPoly M)
theorem rapidity_eval(p:Polynomial ℂ)(u:ℂ):(rapidityPoly p).eval u=p.eval (rapidity u):=by
  simp [rapidityPoly,rapidity,eval_comp]
theorem physP0_eval(M:ℕ)(u:ℂ):(physP0 M).eval u=q (2*M) u:=by
  rw [physP0,rapidity_eval,f_eval,q]
theorem physP0_plus(M:ℕ):(physP0 M).eval (I/2)=1:=by rw [physP0_eval,q_plus,sign_even]
theorem physP0_minus(M:ℕ):(physP0 M).eval (-I/2)=1:=by rw [physP0_eval,q_minus]

def pD1(p:Polynomial ℂ)(u:ℂ):ℂ:=p.derivative.eval u
def pD2(p:Polynomial ℂ)(u:ℂ):ℂ:=p.derivative.derivative.eval u
def pD3(p:Polynomial ℂ)(u:ℂ):ℂ:=p.derivative.derivative.derivative.eval u
def pLD1(p:Polynomial ℂ)(u:ℂ):ℂ:=pD1 p u/p.eval u
def pLD2(p:Polynomial ℂ)(u:ℂ):ℂ:=pD2 p u/p.eval u-(pLD1 p u)^2
def pLD3(p:Polynomial ℂ)(u:ℂ):ℂ:=pD3 p u/p.eval u-
    3*pD2 p u*pD1 p u/(p.eval u)^2+2*(pD1 p u)^3/(p.eval u)^3

theorem pLD1_jet {p:Polynomial ℂ}{u:ℂ}(N:p.eval u≠0):
    HasDerivAt (pLD1 p) (pLD2 p u) u:=by
  unfold pLD2 pLD1 pD1 pD2
  convert (p.derivative.hasDerivAt u).div (p.hasDerivAt u) N using 1
  field_simp [N] <;>ring
theorem pLD2_jet {p:Polynomial ℂ}{u:ℂ}(N:p.eval u≠0):
    HasDerivAt (pLD2 p) (pLD3 p u) u:=by
  unfold pLD2 pLD3 pD3 pD2 pD1
  convert ((p.derivative.derivative.hasDerivAt u).div (p.hasDerivAt u) N).sub ((pLD1_jet N).pow 2) using 1
  unfold pLD2 pLD1 pD2 pD1
  norm_num
  field_simp [N] <;>ring

def pMix(p r:Polynomial ℂ)(u:ℂ):ℂ:=pD1 r u/p.eval u-r.eval u*pD1 p u/(p.eval u)^2
def pPacketLD(p r:Polynomial ℂ)(t u:ℂ):ℂ:=(pD1 p u+t*pD1 r u)/(p.eval u+t*r.eval u)

theorem pPacket_t_jet {p r:Polynomial ℂ}{u:ℂ}(N:p.eval u≠0):
    HasDerivAt (fun t:ℂ=>pPacketLD p r t u) (pMix p r u) 0:=by
  have A:HasDerivAt (fun t:ℂ=>pD1 p u+t*pD1 r u) (pD1 r u) 0:=by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (pD1 r u)).const_add (pD1 p u)
  have B:HasDerivAt (fun t:ℂ=>p.eval u+t*r.eval u) (r.eval u) 0:=by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (r.eval u)).const_add (p.eval u)
  unfold pPacketLD pMix
  convert A.div B (by simpa using N) using 1
  simp
  field_simp [N] <;>ring

def finiteGammaFour(M:ℕ):ℂ:=
    I*(pLD3 (physP0 M) (I/2)-pLD3 (physP0 M) (-I/2))+
    2*I*(pMix (physP0 M) (physP1 M) (I/2)-pMix (physP0 M) (physP1 M) (-I/2))

theorem finiteGamma_normalized(M:ℕ):
    finiteGammaFour M=
     I*((pD3 (physP0 M) (I/2)-3*pD2 (physP0 M) (I/2)*pD1 (physP0 M) (I/2)+2*(pD1 (physP0 M) (I/2))^3)-
        (pD3 (physP0 M) (-I/2)-3*pD2 (physP0 M) (-I/2)*pD1 (physP0 M) (-I/2)+2*(pD1 (physP0 M) (-I/2))^3))+
     2*I*((pD1 (physP1 M) (I/2)-(physP1 M).eval (I/2)*pD1 (physP0 M) (I/2))-
        (pD1 (physP1 M) (-I/2)-(physP1 M).eval (-I/2)*pD1 (physP0 M) (-I/2))):=by
  unfold finiteGammaFour pLD3 pMix
  rw [physP0_plus,physP0_minus]
  norm_num

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.nlo_spec
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.pLD2_jet
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.pPacket_t_jet
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.finiteGamma_normalized
