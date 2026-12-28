import AdS5CFT4.Moduli.LLMGinibreDensity

/-! Complex unitary changes of every independent Ginibre column preserve
the *original* entry measure. Only uniqueness up to scale of the additive
Haar measure is needed on ℓ²; its scale is not silently identified with
the Pi-product normalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open Real MeasureTheory Set
open scoped Topology ENNReal NNReal BigOperators
abbrev Vec(ι:Type*)[Fintype ι]:=EuclideanSpace ℂ ι
def pack (ι:Type*)[Fintype ι]:(ι→ℂ) ≃L[ℂ] Vec ι:=(PiLp.continuousLinearEquiv 2 ℂ (fun _:ι↦ℂ)).symm
def haar(ι:Type*)[Fintype ι]:Measure (Vec ι):=volume.map (pack ι)
instance haar_volume(ι:Type*)[Fintype ι]: (haar ι).IsAddHaarMeasure:=(pack ι).isAddHaarMeasure_map _
theorem pack_preserves(ι:Type*)[Fintype ι]:
    MeasurePreserving (pack ι).toHomeomorph.toMeasurableEquiv volume (haar ι):=
  ⟨(pack ι).continuous.measurable,rfl⟩
theorem pack_norm{ι:Type*}[Fintype ι](x:ι→ℂ):‖pack ι x‖^2=∑i,‖x i‖^2:=EuclideanSpace.norm_sq_eq _
def action {ι:Type*}[Fintype ι](u:Vec ι≃ₗᵢ[ℂ]Vec ι):(ι→ℂ)≃L[ℂ](ι→ℂ):=
  (pack ι).trans (u.toContinuousLinearEquiv.trans (pack ι).symm)
theorem action_norm {ι:Type*}[Fintype ι](u:Vec ι≃ₗᵢ[ℂ]Vec ι)(x:ι→ℂ):‖pack ι (action u x)‖=‖pack ι x‖:=by
  simp [action]
theorem action_haar{ι:Type*}[Fintype ι](u:Vec ι≃ₗᵢ[ℂ]Vec ι):
    MeasurePreserving (action u) volume volume:=by
  let c:=Measure.addHaarScalarFactor (haar ι) (volume : Measure (Vec ι))
  have scale:haar ι=c • (volume:Measure (Vec ι)):=Measure.isAddLeftInvariant_eq_smul _ _
  let ru:Vec ι≃ₗᵢ[ℝ]Vec ι:=⟨u.toLinearEquiv.restrictScalars ℝ,u.norm_map⟩
  have up:MeasurePreserving u (haar ι) (haar ι):=by
    refine ⟨u.continuous.measurable,?_⟩
    rw [scale,Measure.map_smul,show Measure.map u (volume:Measure (Vec ι))=volume from ru.measurePreserving.map_eq];exact u.continuous.aemeasurable
  exact (pack_preserves ι).symm.comp (up.comp (pack_preserves ι))

theorem columns_unitary{ι:Type*}[Fintype ι](u:Vec ι≃ₗᵢ[ℂ]Vec ι):
    MeasurePreserving (action u) (ensemble ι) (ensemble ι):=by
  have p:=action_haar u
  have d(x:ι→ℂ):joint (action u x)=joint x:=by
    apply NNReal.eq;rw [radial_joint,radial_joint,←pack_norm,action_norm,pack_norm]
  rw [joint_density]
  refine ⟨p.measurable,?_⟩;ext s hs
  rw [Measure.map_apply p.measurable hs,withDensity_apply _ (p.measurable hs),withDensity_apply _ hs]
  have z:=p.setLIntegral_comp_preimage_emb (action u).toHomeomorph.measurableEmbedding (fun x↦(joint x:ℝ≥0∞)) s
  simpa only [d] using z

theorem orthogonal_axis {n:ℕ}(x:Fin (n+1)→ℂ):
    ∃u:Vec (Fin (n+1))≃ₗᵢ[ℂ]Vec (Fin (n+1)),
      action u x=Pi.single 0 ((‖pack _ x‖:ℝ):ℂ):=by
  classical
  let e:=pack (Fin (n+1))
  let v:=e x
  by_cases vz:v=0
  · have xx:x=0:=e.injective (by simpa only [map_zero] using vz)
    subst x;exact ⟨LinearIsometryEquiv.refl ℂ _,by simp⟩
  have pos:=norm_pos_iff.mpr vz
  let w:Vec (Fin (n+1)):=((‖v‖⁻¹:ℝ):ℂ) • v
  have unit:‖w‖=1:=by simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos pos,inv_mul_cancel₀ pos.ne']
  have orth:Orthonormal ℂ (({0}:Set (Fin (n+1))).domRestrict (fun _↦w)):=by
    rw [orthonormal_iff_ite]
    intro i j;have ij:i=j:=Subsingleton.elim _ _
    subst j;simpa [inner_self_eq_norm_sq_to_K,unit]
  have dim:Module.finrank ℂ (Vec (Fin (n+1)))=Fintype.card (Fin (n+1)):=finrank_euclideanSpace
  obtain ⟨b,hb⟩:=Orthonormal.exists_orthonormalBasis_extension_of_card_eq dim orth
  have b0:b 0=w:=hb 0 (by simp)
  have normback:v=(‖v‖:ℂ) • w:=by unfold w;rw [smul_smul];simp [pos.ne']
  refine ⟨b.repr,?_⟩
  have got:b.repr v=(‖v‖:ℂ) • EuclideanSpace.single 0 1:=by
    conv_lhs=>rw [normback,←b0,map_smul,b.repr_self]
  change (pack _).symm (b.repr v)=_;rw [got,map_smul]
  change (‖v‖:ℂ) • (Pi.single (0:Fin (n+1)) (1:ℂ))=Pi.single 0 (‖v‖:ℂ)
  funext i;by_cases h:i=0 <;> simp [h,Pi.single_apply]
#print axioms columns_unitary
#print axioms orthogonal_axis
end AdS5CFT4.Moduli.LLM.Ginibre
