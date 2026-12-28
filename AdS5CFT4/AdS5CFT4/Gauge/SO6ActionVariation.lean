import AdS5CFT4.Gauge.SO6Noether
/-! Literal variation of the summed 5d parity-even action with all
spacetime directions and Lorentz signs. The input is the stated
SL(6)/SO(6) gauged action (not a proof of its nonlinear 10d uplift).
No commuting scalar color matrix or diagonal Cartan truncation is used.
-/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators
open AdS5CFT4.Gauge.IIBLinear (EntryJet)

def localAction(g:ℝ)(T:Mat)(A:Ix→Mat)(dT:Ix→Mat)(dA:Ix→Ix→Mat):ℝ:=
  parityEvenKinetic T (fun i=>cov g (A i) T (dT i)) (curvature g A dA)-potential g T

def vectorVariation(g:ℝ)(T:Mat)(P:Ix→Mat)(F:Ix→Ix→Mat)(B:Ix→Mat)(DB:Ix→Ix→Mat):ℝ:=
  (∑i:Ix,lorentz i*(g/2*(B i*scalarCurrent T (P i)).trace))+
  ∑i:Ix,∑j:Ix,lorentz i*lorentz j*(((DB i j-DB j i)*displacement T (F i j)).trace/4)

theorem true_local_vector_variation {T:Mat}(hn:T.det≠0)(g:ℝ)
    (A B:Ix→Mat)(dT:Ix→Mat)(dA dB:Ix→Ix→Mat):
    HasDerivAt (fun t=>localAction g T (variedA A B t) dT (variedPart dA dB t))
      (vectorVariation g T (fun i=>cov g (A i) T (dT i)) (curvature g A dA) B
        (fun i j=>cov g (A i) (B j) (dB i j))) 0:=by
  unfold localAction parityEvenKinetic vectorVariation variedA
  have S:=HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _=>(actual_scalar_connection_variation hn g (A i) (B i) (dT i)).const_mul (lorentz i))
  have V:=HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _=>HasDerivAt.fun_sum (u:=Finset.univ)
      (fun j _=>(actual_gauge_connection_variation hn g A B dA dB i j).const_mul (lorentz i*lorentz j)))
  apply ((S.fun_add V).sub_const (potential g T)).congr_deriv
  rfl

theorem actual_cov_scalar_variation(g:ℝ)(A T H dT dH:Mat):
    EntryJet (fun t:ℝ=>cov g A (T+t•H) (dT+t•dH)) (cov g A H dH) 0:=by
  have E:=addJet (affineJet dT dH 0)
    (smulJet g (bracketJet (constantJet A 0) (affineJet T H 0)))
  unfold cov
  simpa [bracket] using E

def scalarVariation(g:ℝ)(T H:Mat)(P DH:Ix→Mat)(F:Ix→Ix→Mat):ℝ:=
  (∑i:Ix,lorentz i*((H*T⁻¹*P i*T⁻¹*P i*T⁻¹).trace/2-(DH i*T⁻¹*P i*T⁻¹).trace/2))+
  (∑i:Ix,∑j:Ix,lorentz i*lorentz j*(-(H*T⁻¹*F i j*T⁻¹*F i j*T⁻¹).trace/4))-
    g^2*(H*((2:ℝ)•T-T.trace•(1:Mat))).trace

theorem true_local_scalar_variation {T:Mat}(hn:T.det≠0)(g:ℝ)(H:Mat)
    (A:Ix→Mat)(dT dH:Ix→Mat)(dA:Ix→Ix→Mat):
    HasDerivAt (fun t:ℝ=>localAction g (T+t•H) A (fun i=>dT i+t•dH i) dA)
      (scalarVariation g T H (fun i=>cov g (A i) T (dT i))
        (fun i=>cov g (A i) H (dH i)) (curvature g A dA)) 0:=by
  have T0: (T+(0:ℝ)•H).det≠0:=by simpa using hn
  have S:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>
    (true_scalar_variation (affineJet T H 0)
      (actual_cov_scalar_variation g (A i) T H (dT i) (dH i)) T0).const_mul (lorentz i))
  have V:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>HasDerivAt.fun_sum (u:=Finset.univ)
    (fun j _=>(true_gauge_variation (affineJet T H 0) (constantJet (curvature g A dA i j) 0) T0).const_mul
      (lorentz i*lorentz j)))
  have W:=true_potential_variation g (affineJet T H 0)
  unfold localAction parityEvenKinetic
  apply ((S.fun_add V).fun_sub W).congr_deriv
  simp [scalarVariation,zero_smul,add_zero,zero_mul,Matrix.trace_zero]

#print axioms true_local_vector_variation
#print axioms true_local_scalar_variation
end AdS5CFT4.Gauge.SO6
