import AdS5CFT4.Protected.MultipletCrossJacobian
/-! Actual positive two-variable Feynman polar chart, x=s t,
y=s(1−t), with s>0, 0<t<1. Prove literal Fréchet derivatives,
Jacobian det=s and full injective/surjective domain mapping, and
both Bochner-integral and L1 transport in the original measure. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.ContactLog
open Real Set Filter MeasureTheory
open AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.Witten.Contact.Four
open AdS5CFT4.Protected.Witten.Contact.Four.Mellin
abbrev Domain:=Ioo (0:ℝ) 1 ×ˢ Ioi (0:ℝ)
abbrev Target:=Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
def compactPairs:Measure Pair:=(volume.restrict (Ioo (0:ℝ) 1)).prod rayMeasure

def chart(p:Pair):Pair:=(p.1*p.2,(1-p.1)*p.2)
def J(p:Pair):Pair→L[ℝ] Pair:=
 (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ+p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
 ((-p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ+(1-p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem actual_chart_derivative(p:Pair):HasFDerivAt chart (J p) p:=by
 let F:=ContinuousLinearMap.fst ℝ ℝ ℝ
 let G:=ContinuousLinearMap.snd ℝ ℝ ℝ
 have Fh:HasFDerivAt F F p:=F.hasFDerivAt
 have Gh:HasFDerivAt G G p:=G.hasFDerivAt
 have H:=Fh.mul Gh
 have B:=((hasFDerivAt_const (1:ℝ) p).sub Fh).mul Gh
 have C:=H.prodMk B
 convert C using 1
 · funext q; rfl
 · ext q <;> simp [J,F,G] <;> ring

private def lower:Pair→L[ℝ] Pair:=(ContinuousLinearMap.fst ℝ ℝ ℝ).prod
 ((-1:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ+ContinuousLinearMap.snd ℝ ℝ ℝ)
private def upper(p:Pair):Pair→L[ℝ] Pair:=
 (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ+p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
 (ContinuousLinearMap.snd ℝ ℝ ℝ)
lemma lower_det:lower.toLinearMap.det=1:=by
 have H:=AdS5CFT4.Protected.MultipletCross.triang_det 1 (-1) 1
 change (((1:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
   ((-1:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ+(1:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap.det=1*1 at H
 simpa [lower,one_smul] using H
lemma upper_det(p:Pair):(upper p).toLinearMap.det=p.2:=by
 let E:=Module.Basis.singleton Unit ℝ
 let L:Pair→ₗ[ℝ] Pair:=(upper p).toLinearMap
 change L.det=_
 have A:LinearMap.fst ℝ ℝ ℝ ∘ₗ L ∘ₗ LinearMap.inl ℝ ℝ ℝ=p.2 • LinearMap.id:=by ext x;simp [L,upper]
 have B:LinearMap.snd ℝ ℝ ℝ ∘ₗ L ∘ₗ LinearMap.inl ℝ ℝ ℝ=0:=by ext x;simp [L,upper]
 have C:LinearMap.snd ℝ ℝ ℝ ∘ₗ L ∘ₗ LinearMap.inr ℝ ℝ ℝ=LinearMap.id:=by ext x;simp [L,upper]
 rw [←LinearMap.det_toMatrix (E.prod E),LinearMap.toMatrix_prod_eq_fromBlocks,A,B,C,map_zero,
   Matrix.det_fromBlocks_zero₂₁,LinearMap.det_toMatrix,LinearMap.det_toMatrix]
 simp [LinearMap.det_smul]
theorem actual_chart_det(p:Pair):(J p).toLinearMap.det=p.2:=by
 have H:J p=lower.comp (upper p):=by ext q <;> simp [J,lower,upper] <;> ring
 rw [H]
 change (lower.toLinearMap.comp (upper p).toLinearMap).det=p.2
 rw [LinearMap.det_comp,lower_det,upper_det,one_mul]

lemma chart_image:chart '' Domain=Target:=by
 ext q
 constructor
 · rintro ⟨p,h,rfl⟩
   exact ⟨mul_pos h.1.1 h.2,mul_pos (sub_pos.mpr h.1.2) h.2⟩
 · intro h
   have P:0<q.1+q.2:=add_pos h.1 h.2
   refine ⟨(q.1/(q.1+q.2),q.1+q.2),⟨⟨div_pos h.1 P,(div_lt_one P).2 (by have h2:0<q.2:=h.2;linarith)⟩,P⟩,?_⟩
   apply Prod.ext <;> simp [chart] <;> field_simp [P.ne'] <;>ring
lemma chart_inj:InjOn chart Domain:=by
 intro p hp q hq e
 have H:p.2=q.2:=by
   have E:=congrArg (fun v:Pair=>v.1+v.2) e
   unfold chart at E
   dsimp at E
   linear_combination E
 apply Prod.ext
 · have E:=congrArg Prod.fst e
   change p.1*p.2=q.1*q.2 at E
   rw [←H] at E
   exact mul_right_cancel₀ hp.2.ne' E
 · exact H

lemma pairs_target:pairs=(volume:Measure Pair).restrict Target:=by rw [Measure.volume_eq_prod];exact Measure.prod_restrict ..
lemma pairs_domain:compactPairs=(volume:Measure Pair).restrict Domain:=by rw [Measure.volume_eq_prod];exact Measure.prod_restrict ..
lemma compactPairs_ae:∀ᵐp ∂compactPairs,p∈Domain:=by rw [pairs_domain];exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)

theorem actual_chart_change(f:Pair→ℝ):
 (∫p,f p ∂pairs)=∫p,p.2*f (chart p) ∂compactPairs:=by
 letI:Measure.IsAddHaarMeasure (volume:Measure Pair):=by change Measure.IsAddHaarMeasure ((volume:Measure ℝ).prod (volume:Measure ℝ));infer_instance
 have H:=integral_image_eq_integral_abs_det_fderiv_smul volume (s:=Domain) (f:=chart) (f':=J)
    (measurableSet_Ioo.prod measurableSet_Ioi) (fun _ _=>(actual_chart_derivative _).hasFDerivWithinAt) chart_inj f
 rw [chart_image,←pairs_target,←pairs_domain] at H
 rw [H]
 apply integral_congr_ae
 filter_upwards [compactPairs_ae] with p hp
 change |(J p).toLinearMap.det| • f (chart p)=p.2*f (chart p)
 rw [actual_chart_det,abs_of_pos hp.2,smul_eq_mul]

theorem actual_chart_L1(f:Pair→ℝ)(h:Integrable f pairs):
 Integrable (fun p=>p.2*f (chart p)) compactPairs:=by
 letI:Measure.IsAddHaarMeasure (volume:Measure Pair):=by change Measure.IsAddHaarMeasure ((volume:Measure ℝ).prod (volume:Measure ℝ));infer_instance
 have H:=integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (s:=Domain) (f:=chart) (f':=J)
    (measurableSet_Ioo.prod measurableSet_Ioi) (fun _ _=>(actual_chart_derivative _).hasFDerivWithinAt) chart_inj (g:=f)
 rw [chart_image] at H
 unfold IntegrableOn at H
 rw [←pairs_target,←pairs_domain] at H
 apply (H.mp h).congr
 filter_upwards [compactPairs_ae] with p hp
 change |(J p).toLinearMap.det| • f (chart p)=p.2*f (chart p)
 rw [actual_chart_det,abs_of_pos hp.2,smul_eq_mul]

#print axioms actual_chart_derivative
#print axioms actual_chart_det
#print axioms actual_chart_change
#print axioms actual_chart_L1
end AdS5CFT4.Protected.GlobalQuartic.ContactLog
