import AdS5CFT4.Perturbative.GKPLameDetVariation
import AdS5CFT4.Perturbative.GKPLameGreenWeakInverse

/-! The finite periodic transfer readout logarithmic variation equals
the actual diagonal of the independently verified distributional Green.
This establishes the differential determinant identity in the selected
finite-modulus physical transverse sector, for every ell=-e≥0 (right
derivative at ell=0). Overall functional determinant constant is not fixed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set Filter MeasureTheory Matrix
open scoped Topology Interval

def logPeriodRead(a:ℝ):ℝ:=Real.log (2*Real.cosh a-2)
def logTransferRead(p:Modulus)(ell:ℝ):ℝ:=Real.log (Matrix.trace (euTransfer p (-ell))-2)

theorem logPeriodRead_jet {a:ℝ}(A:0<a):
    HasDerivAt logPeriodRead ((1+Real.exp (-a))/(1-Real.exp (-a))) a:=by
  have P:0<2*Real.cosh a-2:=by linarith [Real.one_lt_cosh.mpr A.ne']
  have Q:0<1-Real.exp (-a):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos A))
  have J:=(((Real.hasDerivAt_cosh a).const_mul 2).sub_const 2).log P.ne'
  unfold logPeriodRead
  convert J using 1
  have E:Real.exp a*Real.exp (-a)=1:=by rw [←Real.exp_add,add_neg_cancel,exp_zero]
  have N:Real.exp a+Real.exp (-a)-2≠0:=by rw [Real.cosh_eq] at P;linarith
  rw [Real.cosh_eq,Real.sinh_eq]
  field_simp [N,Q.ne']
  nlinarith only [E]

theorem green_trace_integral(p:Modulus){e:ℝ}(E:e≤0):
    (∫x in (0:ℝ)..euFullPeriod p,periodicGreen p e x x)=
      (1+euDecay p e)/greenDen p e*(∫x in (0:ℝ)..euFullPeriod p,euProduct p e x):=by
  simp_rw [green_diagonal p E]
  have A:(fun x=>euProduct p e x*(1+euDecay p e)/greenDen p e)=
      fun x=>(1+euDecay p e)/greenDen p e*euProduct p e x:=by funext x;ring
  rw [A,intervalIntegral.integral_const_mul]

theorem actual_logDet_trace_right(p:Modulus){ell:ℝ}(L:0≤ell):
    HasDerivWithinAt (logTransferRead p)
      (∫x in (0:ℝ)..euFullPeriod p,periodicGreen p (-ell) x x) (Ioi ell) ell:=by
  have E:-ell≤0:=neg_nonpos.mpr L
  have A:0<lamA p ell:=euPeriodAction_pos p E
  have J:HasDerivWithinAt (fun t=>logPeriodRead (lamA p t))
      (((1+Real.exp (-(lamA p ell)))/(1-Real.exp (-(lamA p ell))))*
        ((∫x in (0:ℝ)..euFullPeriod p,lamR p ell x)/(2*euRate p (-ell)))) (Ioi ell) ell:=
    (logPeriodRead_jet A).comp_hasDerivWithinAt ell (actual_lamAction_right_jet p L)
  have Q:1-euDecay p (-ell)≠0:=(sub_pos.mpr (euDecay_lt p E).2).ne'
  have B:euRate p (-ell)≠0:=(euRate_pos p E).ne'
  rw [green_trace_integral p E]
  have W:(1+euDecay p (-ell))/greenDen p (-ell)*(∫x in (0:ℝ)..euFullPeriod p,euProduct p (-ell) x)=
      ((1+Real.exp (-(lamA p ell)))/(1-Real.exp (-(lamA p ell))))*
        ((∫x in (0:ℝ)..euFullPeriod p,lamR p ell x)/(2*euRate p (-ell))) :=by
    unfold euDecay at Q
    unfold lamA lamR greenDen euDecay
    field_simp [Q,B] <;>ring
  rw [W]
  apply J.congr
  · intro t T
    unfold logTransferRead logPeriodRead lamA
    rw [euTransfer_trace p (neg_nonpos.mpr (L.trans (show ell≤t from T.le)))]
  · unfold logTransferRead logPeriodRead lamA
    rw [euTransfer_trace p E]

#print axioms actual_logDet_trace_right
end AdS5CFT4.Perturbative.GKP.Lame
