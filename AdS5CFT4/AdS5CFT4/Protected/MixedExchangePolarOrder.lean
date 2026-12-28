import AdS5CFT4.Protected.MixedExchangePolar
import AdS5CFT4.Protected.DerivativeContactBulk

/-! Absolute Fubini in the physical order, after the actual angular
sphere disintegration. The nonnegative original Newton density is
integrable before any Witten variables are changed. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact

def angularized(m:ℕ)(F:E (total m)→ℝ)(u:E 4)(r:ℝ):ℝ:=radialWeight m (fun v=>F (joinM m (v,u))) r
lemma angularized_meas(m:ℕ)(F:E (total m)→ℝ)(h:Measurable F):Measurable (Function.uncurry (angularized m F)):=by
 have Q:Measurable (fun p:(E 4×ℝ)×Sphere m=>F (joinM m (p.1.2 • (p.2:E (aux m)),p.1.1))) :=by
   exact h.comp ((joinM m).measurable.comp (((measurable_snd.comp measurable_fst).smul (measurable_subtype_coe.comp measurable_snd)).prodMk (measurable_fst.comp measurable_fst)))
 change Measurable (fun p:E 4×ℝ=>p.2^(aux m-1)*∫s:Sphere m,F (joinM m (p.2 • (s:E (aux m)),p.1)) ∂angular m)
 exact (measurable_snd.pow_const _).mul Q.stronglyMeasurable.integral_prod_right'.measurable
lemma angularized_nonneg(m:ℕ)(F:E (total m)→ℝ)(h:∀v,0≤F v)(u:E 4){r:ℝ}(hr:0<r):0≤angularized m F u r:=by
 unfold angularized radialWeight
 exact mul_nonneg (pow_nonneg hr.le _) (integral_nonneg fun s=>h _)

theorem actual_physical_polar_order(m:ℕ)(F:E (total m)→ℝ)(hm:Measurable F)(hf:Integrable F)(hn:∀v,0≤F v):
 Integrable (fun P:Point 4=>angularized m F P.2 P.1) (halfSpace 4) ∧
 (∫Y:E (total m),F Y)=∫P:Point 4,angularized m F P.2 P.1 ∂halfSpace 4:=by
 have H:Integrable (fun p:E (aux m)×E 4=>F (joinM m p)) ((volume:Measure (E (aux m))).prod volume):=
  ((joinM_preserving m).integrable_comp_emb (joinM m).measurableEmbedding).mpr hf
 have J:∀ᵐ u:E 4,Integrable (fun v:E (aux m)=>F (joinM m (v,u))):=H.prod_left_ae
 have Js:∀ᵐ u:E 4,IntegrableOn (angularized m F u) (Ioi (0:ℝ)):=J.mono (fun u h=>(polar_slice m _ h).1)
 have EQ:∀ᵐ u:E 4,(∫v:E (aux m),F (joinM m (v,u)))=∫r in Ioi (0:ℝ),angularized m F u r:=J.mono (fun u h=>(polar_slice m _ h).2)
 have I:Integrable (fun u:E 4=>∫r,angularized m F u r ∂rayMeasure):=H.integral_prod_right.congr EQ
 have K:Integrable (Function.uncurry (angularized m F)) ((volume:Measure (E 4)).prod rayMeasure):=by
  apply (integrable_prod_iff (angularized_meas m F hm).aestronglyMeasurable).mpr
  refine ⟨Js, I.congr ?_⟩
  filter_upwards with u
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
  exact (Real.norm_of_nonneg (angularized_nonneg m F hn u hr)).symm
 refine ⟨K.swap,?_⟩
 rw [←(joinM_preserving m).integral_comp' F,integral_prod_symm _ H]
 calc
  _=∫u:E 4,∫r,angularized m F u r ∂rayMeasure := integral_congr_ae EQ
  _=∫p:E 4×ℝ,angularized m F p.1 p.2 ∂(volume.prod rayMeasure):=(integral_prod _ K).symm
  _=_:=by rw [←integral_prod_swap (fun p:Point 4=>angularized m F p.2 p.1)] <;>rfl
#print axioms actual_physical_polar_order
end AdS5CFT4.Protected.Witten.MixedExchange
