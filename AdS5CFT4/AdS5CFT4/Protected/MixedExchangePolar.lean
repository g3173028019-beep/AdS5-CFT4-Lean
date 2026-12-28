import AdS5CFT4.Protected.MixedExchangeNewton

/-! True unit-sphere disintegration of the 2p−2 auxiliary radial
coordinates, including the ordinary surface measure and r^(2p−3)
Jacobian. Absolute integrability of the literal flat kernel is carried
through the measurable equivalence before the bulk Green convolution.
No conditionally integrated angular kernel is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange
open Real MeasureTheory Set Metric Filter
open AdS5CFT4.Protected.Witten
open scoped ENNReal

abbrev Sphere(m:ℕ):=Metric.sphere (0:E (aux m)) 1
def angular(m:ℕ):Measure (Sphere m):=(volume:Measure (E (aux m))).toSphere
instance angularFinite(m:ℕ):IsFiniteMeasure (angular m):=inferInstanceAs (IsFiniteMeasure ((volume:Measure (E (aux m))).toSphere))
def radialWeight(m:ℕ)(F:E (aux m)→ℝ)(r:ℝ):ℝ:=r^(aux m-1)*(∫s:Sphere m,F (r • (s:E (aux m))) ∂angular m)

theorem polar_slice(m:ℕ)(F:E (aux m)→ℝ)(h:Integrable F):
 IntegrableOn (radialWeight m F) (Ioi (0:ℝ)) ∧ (∫v:E (aux m),F v)=∫r in Ioi (0:ℝ),radialWeight m F r:=by
 let e:=homeomorphUnitSphereProd (E (aux m))
 let G:Sphere m×Ioi (0:ℝ)→ℝ:=fun p=>F (p.2.val • (p.1:E (aux m)))
 have M:MeasurePreserving e (volume.comap Subtype.val) ((angular m).prod (Measure.volumeIoiPow (aux m-1))):=by
  simpa [e,angular,E] using (volume:Measure (E (aux m))).measurePreserving_homeomorphUnitSphereProd
 have EF:(fun x:({0}ᶜ:Set (E (aux m)))=>G (e x))=fun x=>F x.val:=by
  funext x;unfold G
  change F ((e x).2.val • ((e x).1:E (aux m)))=F x.val
  have T:((e.symm (e x)).val:E (aux m))=(e x).2.val • ((e x).1:E (aux m)):=by
   simpa [e] using homeomorphUnitSphereProd_symm_apply_coe (E:=E (aux m)) (e x)
  rw [←T,e.symm_apply_apply]
 have I0:Integrable (fun x:({0}ᶜ:Set (E (aux m)))=>F x.val) (volume.comap Subtype.val):=
  (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0:E (aux m))).compl).mp h.integrableOn
 have I:Integrable G ((angular m).prod (Measure.volumeIoiPow (aux m-1))):=by
  apply (M.integrable_comp_emb e.measurableEmbedding).mp
  rw [show G∘e=(fun x:({0}ᶜ:Set (E (aux m)))=>F x.val) from EF];exact I0
 have J:=I.integral_prod_right
 have W:IntegrableOn (radialWeight m F) (Ioi (0:ℝ)):=by
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr
  rw [Measure.volumeIoiPow] at J
  have B:Measurable (fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.val^(aux m-1))):=(measurable_subtype_coe.pow_const _).ennreal_ofReal
  have J':= (integrable_withDensity_iff_integrable_smul' B (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)).mp J
  apply J'.congr
  exact Eventually.of_forall fun r=>by
    have R:0≤r.val^(aux m-1):=pow_nonneg r.property.le _
    change (ENNReal.ofReal (r.val^(aux m-1))).toReal • (∫s:Sphere m,G (s,r) ∂angular m)=radialWeight m F r.val
    rw [ENNReal.toReal_ofReal R];rfl
 refine ⟨W,?_⟩
 calc
  _=∫v:({0}ᶜ:Set (E (aux m))),F v.val ∂volume.comap Subtype.val:=by
    rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x:E (aux m)=>F x),restrict_compl_singleton]
  _=∫p:Sphere m×Ioi (0:ℝ),G p ∂(angular m).prod (Measure.volumeIoiPow (aux m-1)):=by
    rw [←M.integral_comp e.measurableEmbedding G,EF]
  _=∫r:Ioi (0:ℝ),∫s:Sphere m,G (s,r) ∂angular m ∂Measure.volumeIoiPow (aux m-1):=integral_prod_symm _ I
  _=_:=by
    unfold Measure.volumeIoiPow
    simp only [ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul,integral_subtype_comap measurableSet_Ioi (fun a:ℝ=>Real.toNNReal (a^(aux m-1)) • (∫s:Sphere m,F (a • (s:E (aux m))) ∂angular m))]
    · apply setIntegral_congr_fun measurableSet_Ioi;intro r hr
      change Real.toNNReal (r^(aux m-1)) • (∫s:Sphere m,F (r • (s:E (aux m))) ∂angular m)=radialWeight m F r
      rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.le _)];rfl
    · exact (measurable_subtypeVal.pow_const _).real_toNNReal

#print axioms polar_slice
end AdS5CFT4.Protected.Witten.MixedExchange
