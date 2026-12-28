import AdS5CFT4.Protected.BFExchangeNewton
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
/-! # Genuine transverse polar measure for the auxiliary Newton representation
The last four coordinates carry the boundary Euclidean volume. The first
two coordinates are converted to (height,angle), with radial Jacobian r. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real MeasureTheory Set Filter Contact Four

def zip6 (x:ℝ×ℝ) (u:E4) : E6:=WithLp.toLp 2 ![x.1,x.2,u 0,u 1,u 2,u 3]

private def tailM : (ℝ×E4) ≃ᵐ (Fin 5→ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 4→ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _:Fin 5=>ℝ) 0).symm
def zipM : ((ℝ×ℝ)×E4) ≃ᵐ E6 :=
  (MeasurableEquiv.prodAssoc : ((ℝ×ℝ)×E4) ≃ᵐ (ℝ×ℝ×E4)).trans (((MeasurableEquiv.refl ℝ).prodCongr tailM).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _:Fin 6=>ℝ) 0).symm.trans (MeasurableEquiv.toLp 2 (Fin 6→ℝ))))

private lemma tailM_mp : MeasurePreserving tailM := by
  apply (volume_preserving_piFinSuccAbove (fun _:Fin 5=>ℝ) 0).symm.comp
  exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 4))

lemma zipM_mp : MeasurePreserving zipM := by
  unfold zipM
  rw [Measure.volume_eq_prod (ℝ×ℝ) E4,Measure.volume_eq_prod ℝ ℝ]
  simp only [MeasurableEquiv.coe_trans]
  have z:MeasurePreserving (fun q:ℝ×ℝ×E4=>(q.1,tailM q.2)) ((volume:Measure ℝ).prod ((volume:Measure ℝ).prod volume)) ((volume:Measure ℝ).prod volume) :=
    (MeasurePreserving.id volume).prod tailM_mp
  exact (((PiLp.volume_preserving_toLp (Fin 6)).comp
    (volume_preserving_piFinSuccAbove (fun _:Fin 6=>ℝ) 0).symm).comp z).comp
    (measurePreserving_prodAssoc (volume:Measure ℝ) (volume:Measure ℝ) (volume:Measure E4))

lemma zipM_eval (p:(ℝ×ℝ)×E4) : zipM p=zip6 p.1 p.2 := by
  ext i;fin_cases i <;> rfl

theorem polar_six (F:E6→ℝ) (hf:Integrable F) :
   (∫ X,F X)=∫ u:E4,∫ p in (Ioi (0:ℝ)) ×ˢ (Ioo (-π) π),
     p.1*F (zip6 (p.1*cos p.2,p.1*sin p.2) u) := by
  have h:Integrable (fun p:(ℝ×ℝ)×E4=>F (zipM p)):= (zipM_mp.integrable_comp_emb zipM.measurableEmbedding).2 hf
  rw [←zipM_mp.integral_comp' F,Measure.volume_eq_prod (ℝ×ℝ) E4,integral_prod_symm _ h]
  apply integral_congr_ae;filter_upwards with u
  simp_rw [zipM_eval]
  rw [←integral_comp_polarCoord_symm]
  rfl

lemma zip_dist (a b:ℝ×ℝ) (u v:E4) :
    (dist (zip6 a u) (zip6 b v))^2=(a.1-b.1)^2+(a.2-b.2)^2+dist u v^2 := by
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
  simp [zip6,Fin.sum_univ_succ] <;> ring

lemma polar_lift (r θ z:ℝ) (u v:E4) : dist (zip6 (r*cos θ,r*sin θ) u) (lift6 z v)^2=
    r^2+z^2-2*r*z*cos θ+dist u v^2 := by
  change dist (zip6 _ u) (zip6 (z,0) v)^2=_
  rw [zip_dist];dsimp;linear_combination r^2*Real.sin_sq_add_cos_sq θ
end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.polar_six
