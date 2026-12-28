import AdS5CFT4.Protected.BFExchangePolarMeasure
import AdS5CFT4.Protected.DerivativeContactBulk
/-! # Honest Fubini for the AdS bulk radial-angle Green representation
The Newton integrand is positive off finitely many points, not a conditionally
integrated distribution. The chart is unimodular before the planar polar
Jacobian. Hence the height/angle/spatial integral can be put into the
physical AdS order, with the internal angle genuinely integrated out. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real MeasureTheory Set Filter Contact Four
abbrev angles:=volume.restrict (Ioo (-π) π)
abbrev RA:=rayMeasure.prod angles

lemma ra_eq : RA=(volume:Measure (ℝ×ℝ)).restrict (Ioi 0 ×ˢ Ioo (-π) π) := by
  rw [Measure.volume_eq_prod];exact Measure.prod_restrict .. 

def pj (f:E6→ℝ) (u:E4) (p:ℝ×ℝ) :=p.1*f (zipM ((p.1*cos p.2,p.1*sin p.2),u))

private lemma pos_integral {A:Type*} [MeasurableSpace A] {μ:Measure A} {f:A→ℝ} (hn:μ≠0)
    (h:Integrable f μ) (hp:∀ᵐ a ∂μ,0<f a) : 0<∫ a,f a ∂μ := by
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ e=>e.le) h).mpr
  have he:Function.support f=ᵐ[μ] univ:=hp.mono fun _ H=>by simp [Function.mem_support,H.ne']
  rw [measure_congr he];exact Measure.measure_univ_pos.mpr hn

lemma pj_slice (f:E6→ℝ) (u:E4) : (∫ p,pj f u p ∂RA)=∫ q:ℝ×ℝ,f (zip6 q u) := by
  rw [ra_eq,←integral_comp_polarCoord_symm (fun q=>f (zip6 q u))]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  rintro ⟨r,θ⟩ _;unfold pj;rw [zipM_eval];rfl

theorem polar_order (f:E6→ℝ) (hm:Measurable f) (hf:Integrable f) (nonneg:∀ x,0≤f x)
    (pos:∀ᵐ x:E6,0<f x) : (∫ X,f X)=
    ∫ P:Point 4,(∫ θ,pj f P.2 (P.1,θ) ∂angles) ∂halfSpace 4 := by
  have Z : Integrable (fun q:(ℝ×ℝ)×E4=>f (zipM q)) ((volume:Measure (ℝ×ℝ)).prod volume) :=
    (zipM_mp.integrable_comp_emb zipM.measurableEmbedding).2 hf
  have hp : ∀ᵐ q:(ℝ×ℝ)×E4 ∂(volume.prod volume),0<f (zipM q):=zipM_mp.quasiMeasurePreserving.ae pos
  have sp : ∀ᵐ u:E4,∀ᵐ p:ℝ×ℝ,0<f (zipM (p,u)):=Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)
  have O : (∫ u,∫ p,pj f u p ∂RA)=∫ X,f X := by
    simp_rw [pj_slice];rw [←zipM_mp.integral_comp' f,Measure.volume_eq_prod (ℝ×ℝ) E4,integral_prod_symm _ Z]
    simp_rw [zipM_eval]
  have H : Integrable (Function.uncurry (pj f)) ((volume:Measure E4).prod RA) := by
    apply positive_fubini
    · change Measurable (fun up:E4×(ℝ×ℝ)=>up.2.1*f (zipM ((up.2.1*cos up.2.2,up.2.1*sin up.2.2),up.1)))
      have z:=zipM.measurable;fun_prop
    · filter_upwards with u
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))))] with p hr
      exact mul_nonneg (le_of_lt hr) (nonneg _)
    · filter_upwards [sp,Z.prod_left_ae] with u uP uI
      rw [pj_slice]
      simpa only [zipM_eval] using pos_integral (μ:=volume) (NeZero.ne _) uI uP
    · rw [O];exact pos_integral (NeZero.ne _) hf pos
  let E:=measurePreserving_prodAssoc (volume:Measure E4) rayMeasure angles
  have J:Integrable (fun q:(E4×ℝ)×ℝ=>pj f q.1.1 (q.1.2,q.2)) (((volume:Measure E4).prod rayMeasure).prod angles) :=
    (E.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).2 H
  have T: (∫ u,∫ p,pj f u p ∂RA)=∫ q:E4×ℝ,∫ θ,pj f q.1 (q.2,θ) ∂angles ∂(volume.prod rayMeasure) := by
    change (∫ u,∫ p,Function.uncurry (pj f) (u,p) ∂RA)=_
    rw [←integral_prod _ H,←E.integral_comp' (Function.uncurry (pj f))]
    exact integral_prod _ J
  rw [←O,T,←integral_prod_swap (fun q:E4×ℝ=>∫ θ,pj f q.1 (q.2,θ) ∂angles)]
  rfl
end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.polar_order
