import AdS5CFT4.Moduli.LLMCausalHalfplane
/-! Sharp halfplane maximization of the true first Poisson moment.
An equality would force inclusion (modulo null sets) of a halfplane,
which has infinite Euclidean area. Thus any black droplet of finite
positive area has a strict, not weak, causal inequality. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Causal
open Real Set MeasureTheory Filter
open HalfPlane (tail tail_meas)

theorem tail_volume(q:ℝ):volume (tail q)=⊤:=by
  have H:tail q=Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ Ioi q):=by
    ext p;simp [tail]
  rw [H,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_univ,Real.volume_Ioi]
  simp

theorem mass_positive_iff {E:Set ℂ}(em:MeasurableSet E){y:ℝ}(yp:0<y):
    0<mass E y ↔0<volume E:=by
  unfold mass
  rw [←integral_indicator em,integral_pos_iff_support_of_nonneg
    (fun p=>Set.indicator_nonneg (fun _ _=>nonneg_K _ _) p) ((K_int yp).indicator em)]
  have S:Function.support (fun p=>E.indicator (K y) p)=E:=by
    ext p
    by_cases hp:p∈E <;> simp [Function.mem_support,hp,(positive_K yp p).ne']
  change 0<volume (Function.support (fun p=>E.indicator (K y) p)) ↔ _
  rw [S]

theorem mass_in_unit {E:Set ℂ}(em:MeasurableSet E)(ep:0<volume E)(ef:volume E≠⊤)
    {y:ℝ}(yp:0<y):0<mass E y ∧ mass E y<1:=by
  have U:volume (univ:Set ℂ)=⊤:=top_unique ((tail_volume 0) ▸ measure_mono (subset_univ (tail 0)))
  have cp:0<volume Eᶜ:=by
    by_contra h
    have e0:volume Eᶜ=0:=le_antisymm (not_lt.mp h) zero_le
    have A:=measure_add_measure_compl (μ:=volume) em
    rw [e0,add_zero,U] at A
    exact ef A
  have P:= (mass_positive_iff em.compl yp).2 cp
  have S:=integral_add_compl em (K_int yp)
  change mass E y+mass Eᶜ y=∫p:ℂ,K y p at S
  rw [K_mass yp] at S
  exact ⟨(mass_positive_iff em yp).2 ep,by linarith⟩

def contrast(E:Set ℂ)(y q:ℝ)(p:ℂ):ℝ:=E.indicator (fun p=>(p.im-q)*K y p) p
theorem contrast_integrable {E:Set ℂ}(em:MeasurableSet E){y:ℝ}(yp:0<y)(q:ℝ):
    Integrable (contrast E y q):=by
  have h:Integrable (fun p:ℂ=>(p.im-q)*K y p):=by
    simp_rw [sub_mul]
    exact (im_integrable yp).sub ((K_int yp).const_mul q)
  exact h.indicator em

theorem contrast_value {E:Set ℂ}(em:MeasurableSet E){y:ℝ}(yp:0<y)(q:ℝ):
    (∫p,contrast E y q p)=imMoment E y-q*mass E y:=by
  unfold contrast
  rw [integral_indicator em]
  simp_rw [sub_mul]
  rw [integral_sub (im_integrable yp).integrableOn ((K_int yp).const_mul q).integrableOn,
    integral_const_mul]
  rfl

theorem contrast_bound(E:Set ℂ){y:ℝ}(yp:0<y)(q:ℝ)(p:ℂ):
    contrast E y q p≤contrast (tail q) y q p:=by
  by_cases hp:p∈E <;>by_cases ht:p∈tail q
  · simp [contrast,hp,ht]
  · simp [contrast,hp,ht]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp ht)) (nonneg_K _ _)
  · simp [contrast,hp,ht]
    exact mul_nonneg (sub_nonneg.mpr (le_of_lt ht)) (nonneg_K _ _)
  · simp [contrast,hp,ht]

theorem contrast_strict {E:Set ℂ}(em:MeasurableSet E)(ef:volume E≠⊤){y:ℝ}(yp:0<y)(q:ℝ):
    (∫p,contrast E y q p)<∫p,contrast (tail q) y q p:=by
  have L:=contrast_integrable em yp q
  have R:=contrast_integrable (tail_meas q) yp q
  have h:contrast E y q≤ᵐ[volume] contrast (tail q) y q:=
    .of_forall (contrast_bound E yp q)
  refine lt_of_le_of_ne (integral_mono_ae L R h) ?_
  intro e
  have H:contrast E y q=ᵐ[volume] contrast (tail q) y q:=
    (integral_eq_iff_of_ae_le L R h).mp e
  have sub:tail q≤ᵐ[volume]E:=by
    filter_upwards [H] with p hp ht
    by_contra hn
    simp only [contrast,indicator_of_mem ht,indicator_of_notMem hn] at hp
    exact (mul_pos (sub_pos.mpr ht) (positive_K yp p)).ne' hp.symm
  have z:=measure_mono_ae sub
  rw [tail_volume] at z
  exact ef (top_unique z)

theorem sharp_im_moment {E:Set ℂ}(em:MeasurableSet E)(ep:0<volume E)(ef:volume E≠⊤)
    {y:ℝ}(yp:0<y):
    imMoment E y<y*sqrt (mass E y*(1-mass E y)):=by
  obtain ⟨fp,fl⟩:=mass_in_unit em ep ef yp
  let q:=threshold y (mass E y)
  have H:=contrast_strict em ef yp q
  rw [contrast_value em yp,contrast_value (tail_meas q) yp] at H
  obtain ⟨M,I⟩:=matching_threshold yp fp fl
  change mass (tail q) y=mass E y at M
  change imMoment (tail q) y=_ at I
  rw [M,I] at H
  linarith

#print axioms tail_volume
#print axioms mass_in_unit
#print axioms sharp_im_moment
end AdS5CFT4.Moduli.LLM.Causal
