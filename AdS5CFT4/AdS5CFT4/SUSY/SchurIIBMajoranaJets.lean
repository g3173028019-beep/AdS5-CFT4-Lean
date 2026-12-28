import AdS5CFT4.SUSY.SchurIIBMajoranaRRDoublet
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! In the fixed actual gamma frame, taking the two Majorana-Weyl
parts commutes with the genuine real coordinate derivative.
No complex-holomorphic differentiation is assumed. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin

def MWsplitCL : V16 →L[ℝ] (MWfixed × MWfixed) :=
 LinearMap.toContinuousLinearMap MajoranaWeylDecomp.toLinearMap
def MWjoinCL : (MWfixed × MWfixed) →L[ℝ] V16 :=
 LinearMap.toContinuousLinearMap MajoranaWeylDecomp.symm.toLinearMap
lemma MWsplitCL_apply(v:V16):MWsplitCL v=(mwReal v,mwImag v):=rfl
lemma MWjoinCL_apply(p:MWfixed×MWfixed):MWjoinCL p=MWjoin p:=rfl

theorem real_coordinate_jet {f:ℝ→V16}{t:ℝ}{v:V16}
 (h:HasDerivAt f v t):
 HasDerivAt (fun x=>(mwReal (f x),mwImag (f x))) (mwReal v,mwImag v) t:=by
 simpa only [MWsplitCL_apply,Function.comp_def] using
   (MWsplitCL.hasFDerivAt.comp_hasDerivAt t h)

theorem complex_coordinate_jet {f:ℝ→MWfixed×MWfixed}{t:ℝ}
 {p:MWfixed×MWfixed}(h:HasDerivAt f p t):
 HasDerivAt (fun x=>MWjoin (f x)) (MWjoin p) t:=by
 simpa only [MWjoinCL_apply,Function.comp_def] using
   (MWjoinCL.hasFDerivAt.comp_hasDerivAt t h)

/-- The actual chiral coordinate gravitino equation absent a
spin-connection term along that direction (e.g. a normal frame at the
point). The physical RR matrix is the checked literal Clifford input,
and the real derivatives are supplied by the genuine differentiability
of the spinor path rather than independent jet variables. -/
theorem coordinate_RR {s:ℝ→V16}{t:ℝ}{d:V16}
 (hd:HasDerivAt s d t)(f:ℝ)(i:I10):
 (d+((physicalRR f i).submatrix Sum.inl Sum.inl)*ᵥ s t=0)↔
 deriv (fun x=>mwReal (s x)) t-realRR_MW f i (mwImag (s t))=0 ∧
 deriv (fun x=>mwImag (s x)) t+realRR_MW f i (mwReal (s t))=0:=by
 have H:=real_coordinate_jet hd
 have h1:HasDerivAt (fun x=>mwReal (s x)) (mwReal d) t:=H.fst
 have h2:HasDerivAt (fun x=>mwImag (s x)) (mwImag d) t:=H.snd
 rw [h1.deriv,h2.deriv]
 simpa only [MW_recombine] using
   complex_gravitino_to_real f i (mwReal (s t)) (mwImag (s t)) (mwReal d) (mwImag d)
#print axioms real_coordinate_jet
#print axioms complex_coordinate_jet
#print axioms coordinate_RR
end AdS5CFT4.SUSY.IIBSpin
