import AdS5CFT4.Gauge.IIBKKTensorRR
/-! The sphere TT mode differs from the external tensor mode by
which factor of the physical self-dual five-form changes. The
actual sphere volume derivative is zero too, but the stress
variation has the positive sphere Ricci sign. Here product
order is sphere first, AdS second, for the geometric row theorem. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Real Matrix
open AdS5CFT4.Gauge.IIBLinear
open AdS5CFT4.Gauge.IIBLinear.GL
open AdS5CFT4.Gauge.IIBProduct (I J M MM XX block OrientedFrame pull pull_smul)
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Moduli.IIB.RR

theorem true_internal_F5_variation_zero(g s:M)(P:ModeJet)(hs:s.det≠0)
    (tt:TTJet s P)(f:ℝ)(v:I→XX):
    HasDerivAt (fun t:ℝ=>fluxValue g (s+t•(P.Y•P.H)) f v) 0 0:=by
  unfold fluxValue
  have V:=(actual_mode_volume s P hs tt).mul_const (RR.volCoord (fun i=>(v i).2))
  have T:=(V.fun_sub (hasDerivAt_const (0:ℝ) (volumeDensity g*RR.volCoord (fun i=>(v i).1)))).const_mul f
  simpa only [zero_mul,sub_zero,mul_zero] using T

def internalRR(s g:M)(L:ℝ):MM:=block ((4/L^2:ℝ)•s) ((-(4/L^2):ℝ)•g)
def internalRRMode(P:ModeJet)(L:ℝ):MM:=block ((4/L^2:ℝ)•(P.Y•P.H)) 0

def swapIndex(j:J):J:=Sum.elim Sum.inr Sum.inl j

theorem internal_source_original_order(s g:M)(L:ℝ)(i j:J):
 internalRR s g L i j=coordinateRR g s L (swapIndex i) (swapIndex j):=by
 cases i <;>cases j <;>rfl

theorem true_internal_RR_variation(s g:M)(P:ModeJet)(L:ℝ)(i j:J):
 HasDerivAt (fun t:ℝ=>internalRR (s+t•(P.Y•P.H)) g L i j)
   (internalRRMode P L i j) 0:=by
 unfold internalRR internalRRMode
 cases i <;>cases j <;>simp [AdS5CFT4.Gauge.IIBProduct.block,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
 all_goals try exact hasDerivAt_const (0:ℝ) _
 simpa [mul_assoc] using (((hasDerivAt_id' (0:ℝ)).mul_const (P.Y*P.H _ _)).const_add (s _ _)).const_mul (4/L^2)

#print axioms true_internal_F5_variation_zero
#print axioms internal_source_original_order
#print axioms true_internal_RR_variation
end AdS5CFT4.Protected.KK.InternalTT
