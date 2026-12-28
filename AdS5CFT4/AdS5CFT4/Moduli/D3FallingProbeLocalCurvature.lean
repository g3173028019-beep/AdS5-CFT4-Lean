import AdS5CFT4.Moduli.D3FallingProbeEL
import AdS5CFT4.Gauge.FLRWRicci

/-! Local proper-time FRW curvature on the genuine positive-radius
patch. Do not assume a globally regular scale factor at τ=0, where
this induced metric degenerates. Reuse the original coordinate
connection and its actual jets with an open positive-time domain. -/
noncomputable section
namespace AdS5CFT4.Moduli.FallingProbe
open Matrix Real Set Filter
open scoped Topology BigOperators
open AdS5CFT4.Gauge.FLRW AdS5CFT4.Gauge.IIBLinear

theorem local_gamma_part {a v:ℝ→ℝ}(ap:∀t>0,a t≠0)(da:∀t>0,HasDerivAt a (v t) t)
    {x:X4}{w:ℝ}(xp:0<x 0)(dv:HasDerivAt v w (x 0))(b k i j:Ix4):
    actualGammaPart (frwMetric a) x b k i j=
      if b=0 then gammaTimeJet (a (x 0)) (v (x 0)) w k i j else 0:=by
  unfold actualGammaPart
  have P:∀ᶠ s in 𝓝 (0:ℝ),0<shift x b s 0:=by
    by_cases e:b=0
    · subst b
      filter_upwards [Ioi_mem_nhds (neg_neg_of_pos xp)] with s hs
      have hs':-x 0<s:=hs
      simp only [shift,if_true]
      linarith
    · simp [shift,Ne.symm e,xp]
  have E:(fun s=>actualGamma (frwMetric a) (shift x b s) k i j)=ᶠ[𝓝 (0:ℝ)]
    (fun s=>gammaModel (a (shift x b s 0)) (v (shift x b s 0)) k i j):=by
    filter_upwards [P] with s hs
    exact true_frw_connection (ap _ hs) (da _ hs) k i j
  rw [E.deriv_eq]
  by_cases e:b=0
  · subst b
    simp only [shift,if_true]
    have D:HasDerivAt (fun t=>gammaModel (a t) (v t) k i j)
      (gammaTimeJet (a (x 0)) (v (x 0)) w k i j) (x 0+0):=by
      simpa using gamma_model_jet (ap _ xp) (da _ xp) dv k i j
    exact (D.comp_const_add (x 0) 0).deriv
  · simp [shift,e,Ne.symm e]

theorem local_actual_ricci {a v:ℝ→ℝ}(ap:∀t>0,a t≠0)(da:∀t>0,HasDerivAt a (v t) t)
    {x:X4}{w:ℝ}(xp:0<x 0)(dv:HasDerivAt v w (x 0))(i j:Ix4):
    coordinateRicci (frwMetric a) x i j=ricciModel (a (x 0)) (v (x 0)) w i j:=by
  unfold coordinateRicci
  simp_rw [true_frw_connection (ap _ xp) (da _ xp),local_gamma_part ap da xp dv]
  fin_cases i <;>fin_cases j <;>
    norm_num [Fin.sum_univ_succ,ricciModel,gammaModel,gammaTimeJet,Hubble] <;>
    field_simp [ap _ xp] <;>ring

theorem local_actual_mixed {a v:ℝ→ℝ}(ap:∀t>0,a t≠0)(da:∀t>0,HasDerivAt a (v t) t)
    {x:X4}{w:ℝ}(xp:0<x 0)(dv:HasDerivAt v w (x 0))(i j:Ix4):
    (∑k:Ix4,(frwMetric a x)⁻¹ i k*coordinateRicci (frwMetric a) x k j)=
      if i=j then mixedRicciModel (a (x 0)) (v (x 0)) w i else 0:=by
  have hn(k:Ix4):frwDiag a x k≠0:=by by_cases h:k=0 <;>simp [frwDiag,h,ap _ xp]
  have ID:(frwMetric a x)⁻¹=Matrix.diagonal (fun k=>(frwDiag a x k)⁻¹):=
    AdS5CFT4.Gauge.IIBLinear.GL.Static.diag_inv _ _ hn
  rw [ID]
  simp_rw [local_actual_ricci ap da xp dv]
  simp [Matrix.diagonal_apply,ite_mul,Finset.sum_ite_eq',eq_comm]
  fin_cases i <;>fin_cases j <;>norm_num [frwDiag,mixedRicciModel,ricciModel] <;>
    field_simp [ap _ xp] <;>ring

def inducedScalar(a:ℝ→ℝ)(x:X4):ℝ:=
    ∑i:Ix4,∑k:Ix4,(frwMetric a x)⁻¹ i k*coordinateRicci (frwMetric a) x k i

theorem actual_local_scalar {a v:ℝ→ℝ}(ap:∀t>0,a t≠0)(da:∀t>0,HasDerivAt a (v t) t)
    {x:X4}{w:ℝ}(xp:0<x 0)(dv:HasDerivAt v w (x 0)):
    inducedScalar a x=6*(w/a (x 0)+(v (x 0)/a (x 0))^2):=by
  unfold inducedScalar
  simp_rw [local_actual_mixed ap da xp dv]
  simp only [ite_true]
  exact measured_scalar (a (x 0)) (v (x 0)) w

#print axioms local_gamma_part
#print axioms local_actual_ricci
#print axioms actual_local_scalar
end AdS5CFT4.Moduli.FallingProbe
