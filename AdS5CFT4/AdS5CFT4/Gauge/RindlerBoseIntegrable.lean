import AdS5CFT4.Gauge.RindlerBoseImages
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! The Bose denominator at zero momentum is controlled before
forming the thermal integral: p/(1−e^{−βp})≤p+1/β. Thus the
complex thermal spectral integrand is absolutely integrable on
the full positive half-line, including arbitrarily small p. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Complex Filter Set MeasureTheory
open scoped Topology
theorem bose_norm {a:ℂ}{β p:ℝ}(B:0<β)(P:0<p):
    ‖boseLaplace a β p‖=p*Real.exp (-a.re*p)/(1-Real.exp (-β*p)):=by
  rw [boseLaplace,norm_div,laplace_norm a P.le]
  have D:Complex.exp (-(β:ℂ)*(p:ℂ))=(Real.exp (-β*p):ℂ):=by push_cast;rfl
  rw [D,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))]
theorem positive_bose_bound {β p:ℝ}(B:0<β)(P:0<p):p/(1-Real.exp (-β*p))≤p+1/β:=by
  have N:0<1-Real.exp (-β*p):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have E:0<Real.exp (β*p):=Real.exp_pos _
  have H:(β*p+1)*Real.exp (-β*p)≤1:=by
    rw [show -β*p= -(β*p) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ E,one_mul]
    exact Real.add_one_le_exp _
  have K:(p+1/β)*Real.exp (-β*p)≤1/β:=by
    have Q:=div_le_div_of_nonneg_right H B.le
    calc _=((β*p+1)*Real.exp (-β*p))/β:=by field_simp [B.ne'] <;>ring
         _≤_:=Q
  exact (div_le_iff₀ N).mpr (by nlinarith)
theorem bose_integrable {a:ℂ}{β:ℝ}(A:0<a.re)(B:0<β):
    IntegrableOn (boseLaplace a β) (Ioi 0):=by
  have H:IntegrableOn (fun p=>p*Real.exp (-a.re*p)) (Ioi (0:ℝ)):=
    (laplace_integrable A).norm.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      exact laplace_norm a hp.le)
  have E:=integrableOn_exp_mul_Ioi (a:= -a.re) (neg_lt_zero.mpr A) 0
  have M:IntegrableOn (fun p=>p*Real.exp (-a.re*p)+(1/β)*Real.exp (-a.re*p)) (Ioi (0:ℝ)):=
    H.add (E.const_mul _)
  have K:Continuous (fun p:ℝ=>(p:ℂ)):=Complex.continuous_ofReal
  have C1:Continuous (laplaceMode a):=by
    unfold laplaceMode expMode
    exact K.mul ((continuous_const.mul K).cexp)
  have C2:Continuous (fun p:ℝ=>1-Complex.exp (-(β:ℂ)*(p:ℂ))):=
    continuous_const.sub ((continuous_const.mul K).cexp)
  have C:AEStronglyMeasurable (boseLaplace a β) (volume.restrict (Ioi 0)):=
    (C1.measurable.div C2.measurable).aestronglyMeasurable
  apply Integrable.mono' M C
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  rw [bose_norm B hp]
  calc
    _=(p/(1-Real.exp (-β*p)))*Real.exp (-a.re*p):=by ring
    _≤(p+1/β)*Real.exp (-a.re*p):=mul_le_mul_of_nonneg_right (positive_bose_bound B hp) (Real.exp_pos _).le
    _=_:=by ring
#print axioms bose_integrable
end AdS5CFT4.Gauge.Rindler
