import AdS5CFT4.Protected.KKVectorRadial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
/-! Actual time-slice symplectic norm, not Euclidean spacetime L².
A dimensionless spin-two/shear z^Δ is weighted by z^-3, a covariant
transverse vector z^(Δ−1) by z^-1. Both give z^(2Δ−3). -/
noncomputable section
namespace AdS5CFT4.Protected.KK
open MeasureTheory Set Real
def tensorWeight (d z:ℝ):ℝ:=z^(-3:ℝ)*(z^d)^2
def vectorWeight (d z:ℝ):ℝ:=z^(-1:ℝ)*(RVector.mode d z)^2
lemma tensor_measure {z:ℝ}(hz:0<z)(d:ℝ):tensorWeight d z=z^(2*d-3):=by
 unfold tensorWeight;rw [←rpow_natCast,←rpow_mul hz.le,←rpow_add hz]
 congr 1;ring
lemma vector_measure {z:ℝ}(hz:0<z)(d:ℝ):vectorWeight d z=z^(2*d-3):=by
 unfold vectorWeight RVector.mode;rw [←rpow_natCast,←rpow_mul hz.le,←rpow_add hz]
 congr 1;ring
theorem tensor_selection(d:ℝ):IntegrableOn (tensorWeight d) (Ioo (0:ℝ) 1) ↔ 1<d:=by
 have H:(tensorWeight d)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun z=>z^(2*d-3):=by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz;exact tensor_measure hz.1 d
 rw [integrableOn_congr_fun_ae H,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one];constructor<;>intro h<;>linarith
theorem vector_selection(d:ℝ):IntegrableOn (vectorWeight d) (Ioo (0:ℝ) 1) ↔ 1<d:=by
 have H:(vectorWeight d)=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] fun z=>z^(2*d-3):=by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz;exact vector_measure hz.1 d
 rw [integrableOn_congr_fun_ae H,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one];constructor<;>intro h<;>linarith
end AdS5CFT4.Protected.KK
#print axioms AdS5CFT4.Protected.KK.tensor_selection
#print axioms AdS5CFT4.Protected.KK.vector_selection
