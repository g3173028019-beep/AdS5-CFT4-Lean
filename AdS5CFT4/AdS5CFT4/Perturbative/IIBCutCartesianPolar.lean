import AdS5CFT4.Perturbative.IIBCutShellMeasure

/-! The radial r⁸ measure in true_shell_change is exactly the one from
original nine-dimensional Cartesian momentum Lebesgue measure. This
lemma retains arbitrary angle-dependent nonnegative observables. -/
noncomputable section
namespace AdS5CFT4.Perturbative.IIBCut
open MeasureTheory Set Real Metric Filter
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure sphere8_area)
open scoped ENNReal Topology
abbrev μr:Measure ℝ:=volume.restrict (Ioi 0)
local instance : IsFiniteMeasure sphere8Measure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure Ambient9).toSphere))

theorem space_polar (F:Ambient9→ℝ≥0∞)(fm:Measurable F):
    (∫⁻p:Ambient9,F p)=∫⁻ω:Sphere8,∫⁻r in Ioi (0:ℝ),ENNReal.ofReal (r^8)*F (r • ω.val) ∂volume ∂sphere8Measure:=by
  let e:=homeomorphUnitSphereProd Ambient9
  calc
    _=∫⁻p:({0}ᶜ:Set Ambient9),F p.val ∂volume.comap Subtype.val:=by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _=∫⁻z:Sphere8×Ioi (0:ℝ),F (z.2.val • z.1.val) ∂sphere8Measure.prod (Measure.volumeIoiPow 8):=by
      have L:=(volume:Measure Ambient9).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        e.measurableEmbedding (fun p=>F (e.symm p).val)
      simpa only [e, Homeomorph.symm_apply_apply,homeomorphUnitSphereProd_symm_apply_coe,
        sphere8Measure,show Module.finrank ℝ Ambient9=9 by simp [Ambient9],
        show (9:ℕ)-1=8 by decide] using L
    _=_:=by
      have M:Measurable (fun z:Sphere8×Ioi (0:ℝ)=>F (z.2.val • z.1.val)):=
        fm.comp ((measurable_subtype_coe.comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst))
      rw [lintegral_prod _ M.aemeasurable]
      apply lintegral_congr;intro ω
      change (∫⁻r:Ioi (0:ℝ),F (r.val • ω.val) ∂Measure.volumeIoiPow 8)=_
      have G:Measurable (fun r:Ioi (0:ℝ)=>F (r.val • ω.val)):=fm.comp (measurable_subtype_coe.smul measurable_const)
      rw [Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul _ (measurable_subtype_coe.pow_const 8).ennreal_ofReal G]
      exact lintegral_subtype_comap (s:=Ioi (0:ℝ)) measurableSet_Ioi (fun r:ℝ=>ENNReal.ofReal (r^8)*F (r • ω.val))

/-- Original Cartesian 10-dimensional integration becomes a product of
the angular S⁸ and radial plane variables (p0,r), with Jacobian r⁸. -/
theorem cartesian_polar (F:P10→ℝ≥0∞)(fm:Measurable F):
    (∫⁻p:P10,F p)=∫⁻ω:Sphere8,
      ∫⁻x:ℝ×ℝ in univ×ˢ Ioi (0:ℝ),ENNReal.ofReal (x.2^8)*F (x.1,x.2 • ω.val) ∂volume ∂sphere8Measure:=by
  rw [show (volume:Measure P10)=(volume:Measure ℝ).prod (volume:Measure Ambient9) from rfl,lintegral_prod _ fm.aemeasurable]
  have P(t:ℝ):(∫⁻p:Ambient9,F (t,p))=∫⁻ω:Sphere8,∫⁻r:ℝ,ENNReal.ofReal (r^8)*F (t,r•ω.val) ∂μr ∂sphere8Measure:=
    space_polar _ (fm.comp (measurable_const.prodMk measurable_id))
  simp_rw [P]
  have M:Measurable (fun z:(ℝ×Sphere8)×ℝ=>ENNReal.ofReal (z.2^8)*F (z.1.1,z.2•z.1.2.val)):=by
    apply Measurable.mul (measurable_snd.pow_const 8).ennreal_ofReal
    exact fm.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.smul (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))))
  rw [lintegral_lintegral_swap ((M.lintegral_prod_right' (ν:=μr)).aemeasurable)]
  apply lintegral_congr;intro ω
  rw [show (volume:Measure (ℝ×ℝ))=(volume:Measure ℝ).prod (volume:Measure ℝ) from rfl,
      ←Measure.prod_restrict,Measure.restrict_univ,lintegral_prod]
  exact ((measurable_snd.pow_const 8).ennreal_ofReal.mul
    (fm.comp (measurable_fst.prodMk (measurable_snd.smul measurable_const)))).aemeasurable

/-- Window in the original two positive-energy mass-square constraints. -/
def cartWindow (Q:ℝ)(U:Set (ℝ×ℝ)):Set P10:=
    {p|0<p.1 ∧ p.1<Q ∧ 0<‖p.2‖ ∧ (massSq p,massSq (total Q-p))∈U}
theorem cartWindow_meas (Q:ℝ){U:Set (ℝ×ℝ)}(hm:MeasurableSet U):MeasurableSet (cartWindow Q U):=by
  have A:Continuous (fun p:P10=>massSq p):=by unfold massSq;fun_prop
  have B:Continuous (fun p:P10=>(massSq p,massSq (total Q-p))):=A.prodMk (A.comp (continuous_const.sub continuous_id))
  unfold cartWindow
  exact (measurableSet_lt (measurable_const (a:=(0:ℝ))) measurable_fst).inter
    ((measurableSet_lt measurable_fst (measurable_const (a:=Q))).inter
      ((measurableSet_lt (measurable_const (a:=(0:ℝ))) (continuous_norm.measurable.comp measurable_snd)).inter
        (B.measurable hm)))
theorem cartWindow_pull (Q:ℝ)(U:Set (ℝ×ℝ))(ω:Sphere8){x:ℝ×ℝ}(hx:0<x.2):
    (x.1,x.2•ω.val)∈cartWindow Q U ↔ x∈window Q U:=by
  change (0<x.1 ∧ x.1<Q ∧ 0<‖x.2•ω.val‖ ∧ (massSq (x.1,x.2•ω.val),massSq (total Q-(x.1,x.2•ω.val)))∈U) ↔ _
  simp only [massSq,total,Prod.fst_sub,Prod.snd_sub,zero_sub,norm_neg,norm_smul,
    Real.norm_eq_abs,abs_of_pos hx,mem_sphere_zero_iff_norm.mp ω.property,mul_one,window,source,mem_inter_iff,mem_setOf_eq,mem_preimage,shellVars]
  tauto

#print axioms space_polar
#print axioms cartesian_polar
#print axioms cartWindow_pull
end AdS5CFT4.Perturbative.IIBCut
