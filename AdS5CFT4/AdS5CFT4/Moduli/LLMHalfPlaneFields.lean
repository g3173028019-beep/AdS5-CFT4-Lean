import AdS5CFT4.Moduli.LLMHalfPlaneTails
import AdS5CFT4.Moduli.LLMBlackWhiteBoundary
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
/-! Literal complex planar Lebesgue measure is transported to the
real Cartesian product measure, and Fubini used only for the actual
absolutely integrable half-plane kernels. The orientation is black
Im(w)<0, so z>0 above the interface x₂>0 and V₁<0. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.HalfPlane
open Real Set MeasureTheory Filter
open scoped Topology

def black:Set ℂ:={p|p.im<0}
def tail(x:ℝ):Set ℂ:={p|x<p.im}
theorem black_meas:MeasurableSet black:=measurableSet_lt Complex.continuous_im.measurable measurable_const
theorem tail_meas(x:ℝ):MeasurableSet (tail x):=measurableSet_lt measurable_const Complex.continuous_im.measurable
theorem true_seen(w:ℂ):seen black w=tail w.im:=by
  ext p
  change (w-p).im<0↔w.im<p.im
  rw [Complex.sub_im,sub_neg]

/-- Exact two-dimensional Lebesgue tail integral in the original
displacement coordinates, not an iterated integral defined anew. -/
theorem cartesian_tail(f:ℂ→ℝ)(h:Integrable f)(x:ℝ):
    (∫p in tail x,f p)=∫v in Ioi x,∫u:ℝ,f ⟨u,v⟩:=by
  let G:ℂ→ℝ:=(tail x).indicator f
  have GI:Integrable G:=h.indicator (tail_meas x)
  have J:Integrable (fun p:ℝ×ℝ=>G (Complex.measurableEquivRealProd.symm p)) (volume.prod volume):=by
    exact Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable GI
  rw [←integral_indicator (tail_meas x)]
  change (∫z:ℂ,G z)=_
  rw [←Complex.volume_preserving_equiv_real_prod.symm.integral_comp'
    (g:=G)]
  rw [Measure.volume_eq_prod,integral_prod_symm _ J,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv:x<v
  · simp [G,tail,hv]
  · simp [G,tail,hv]

def fieldX(D:Set ℂ)(w:ℂ)(y:ℝ):ℝ:=∫p in seen D w,VX p.re p.im y
def fieldY(D:Set ℂ)(w:ℂ)(y:ℝ):ℝ:=∫p in seen D w,VY p.re p.im y

theorem actual_halfplane_z(w:ℂ){y:ℝ}(yp:0<y):
    zfield black w y=w.im/(2*distance w.im y):=by
  unfold zfield filling
  rw [true_seen,cartesian_tail _ (K_int yp)]
  simp_rw [K_components]
  change 1/2-(∫v in Ioi w.im,∫u:ℝ,green u v y)=_
  rw [show (fun v:ℝ=>∫u:ℝ,green u v y)=greenRow y from funext (slice_green yp),green_tail yp]
  ring

theorem actual_halfplane_X(w:ℂ){y:ℝ}(yp:0<y):
    fieldX black w y= -1/(2*distance w.im y):=by
  unfold fieldX
  rw [true_seen,cartesian_tail _ (connection_kernels yp).1]
  change (∫v in Ioi w.im,∫u:ℝ,VX u v y)=_
  rw [show (fun v:ℝ=>∫u:ℝ,VX u v y)=vxRow y from funext (slice_VX yp),vx_tail yp]

theorem actual_halfplane_Y(w:ℂ){y:ℝ}(yp:0<y):fieldY black w y=0:=by
  unfold fieldY
  rw [true_seen,cartesian_tail _ (connection_kernels yp).2]
  change (∫v in Ioi w.im,∫u:ℝ,VY u v y)=_
  simp_rw [slice_VY yp]
  exact integral_zero _ _

#print axioms cartesian_tail
#print axioms actual_halfplane_z
#print axioms actual_halfplane_X
#print axioms actual_halfplane_Y
end AdS5CFT4.Moduli.LLM.HalfPlane
