import AdS5CFT4.Protected.VectorScaleCoordinates
/-! # The nontrivial crossing transformation on the positive Mellin quadrant
The crossed physical conformal prefactor contributes U^{-d}; it must not
be omitted. The Jacobian on the two cross-ratios is exactly U^{-3}. -/
noncomputable section
namespace AdS5CFT4.Protected.MultipletCross
open Real Set Filter MeasureTheory
open Witten Witten.Contact Witten.Contact.Four Witten.Contact.Four.Mellin
abbrev Qd:=Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
def flip (uv:Pair):Pair:=(uv.1⁻¹,uv.2*uv.1⁻¹)
private def tri (a b c:ℝ):Pair→L[ℝ] Pair:=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.fst ℝ ℝ ℝ +c • ContinuousLinearMap.snd ℝ ℝ ℝ)
lemma triang_det (a b c:ℝ):(tri a b c).toLinearMap.det=a*c:=by
  let E:=Module.Basis.singleton Unit ℝ
  let L:Pair→ₗ[ℝ] Pair:=(tri a b c).toLinearMap
  change L.det=_
  have p:LinearMap.fst ℝ ℝ ℝ ∘ₗ L ∘ₗ LinearMap.inl ℝ ℝ ℝ=a • LinearMap.id:=by ext x;simp [L,tri]
  have q:LinearMap.fst ℝ ℝ ℝ ∘ₗ L ∘ₗ LinearMap.inr ℝ ℝ ℝ=0:=by ext x;simp [L,tri]
  have r:LinearMap.snd ℝ ℝ ℝ ∘ₗ L ∘ₗ LinearMap.inr ℝ ℝ ℝ=c • LinearMap.id:=by ext x;simp [L,tri]
  rw [←LinearMap.det_toMatrix (E.prod E),LinearMap.toMatrix_prod_eq_fromBlocks, p,q,r,map_zero,Matrix.det_fromBlocks_zero₁₂,LinearMap.det_toMatrix,LinearMap.det_toMatrix]
  simp [LinearMap.det_smul]
private def J (u:Pair):Pair→L[ℝ] Pair:=tri (-(u.1^2)⁻¹) (-u.2*(u.1^2)⁻¹) u.1⁻¹
lemma flip_deriv {u:Pair} (h:0<u.1):HasFDerivAt flip (J u) u:=by
  let F:=ContinuousLinearMap.fst ℝ ℝ ℝ
  let G:=ContinuousLinearMap.snd ℝ ℝ ℝ
  have I:HasFDerivAt (fun x:Pair=>x.1⁻¹) ((ContinuousLinearMap.toSpanSingleton ℝ (-(u.1^2)⁻¹)).comp F) u:=
    (hasFDerivAt_inv h.ne').comp u F.hasFDerivAt
  have H:=I.prodMk (G.hasFDerivAt.mul I)
  let D:Pair→L[ℝ] ℝ:=(ContinuousLinearMap.toSpanSingleton ℝ (-(u.1^2)⁻¹)).comp F
  have E:J u=D.prod (G u • D+u.1⁻¹ • G):=by
    apply ContinuousLinearMap.ext;intro x;apply Prod.ext <;> simp [J,tri,F,G,D,ContinuousLinearMap.toSpanSingleton_apply] <;> ring
  rw [E];exact H
lemma flip_det {u:Pair} (h:0<u.1):|(J u).toLinearMap.det|=u.1⁻¹^3:=by
  rw [J,triang_det,abs_mul,abs_neg,abs_of_pos (by positivity : 0<(u.1^2)⁻¹),abs_of_pos (inv_pos.mpr h)];ring
lemma good {u:Pair} (h:u∈Qd):flip u∈Qd:=by
  change 0<u.1 ∧ 0<u.2 at h
  change 0<u.1⁻¹ ∧ 0<u.2*u.1⁻¹
  exact ⟨inv_pos.mpr h.1,mul_pos h.2 (inv_pos.mpr h.1)⟩
lemma twice {u:Pair} (h:0<u.1):flip (flip u)=u:=by rcases u with ⟨U,V⟩;simp [flip,h.ne']
theorem change_cross (f:Pair→ℝ):
    (∫ uv,f uv ∂pairs)=∫ uv,uv.1⁻¹^3*f (flip uv) ∂pairs:=by
  letI : Measure.IsAddHaarMeasure (volume:Measure Pair):=by change Measure.IsAddHaarMeasure ((volume:Measure ℝ).prod (volume:Measure ℝ));infer_instance
  have hp:pairs=(volume:Measure Pair).restrict Qd:=by rw [Measure.volume_eq_prod];exact Measure.prod_restrict ..
  have im:flip '' Qd=Qd:=by ext x;constructor;rintro ⟨u,h,rfl⟩;exact good h;intro h;exact ⟨flip x,good h,twice h.1⟩
  have inj:Set.InjOn flip Qd:=by intro a ha b hb e;simpa only [twice ha.1,twice hb.1] using congrArg flip e
  have R:=integral_image_eq_integral_abs_det_fderiv_smul volume (s:=Qd) (f:=flip) (f':=J)
    (measurableSet_Ioi.prod measurableSet_Ioi) (fun _ h=>(flip_deriv h.1).hasFDerivWithinAt) inj f
  rw [im,←hp] at R
  rw [R];apply integral_congr_ae;filter_upwards [uv_positive] with u h;rw [flip_det h.1,smul_eq_mul]
theorem change_L1 (f:Pair→ℝ) (hi:Integrable f pairs):
    Integrable (fun uv=>uv.1⁻¹^3*f (flip uv)) pairs:=by
  letI : Measure.IsAddHaarMeasure (volume:Measure Pair):=by change Measure.IsAddHaarMeasure ((volume:Measure ℝ).prod (volume:Measure ℝ));infer_instance
  have hp:pairs=(volume:Measure Pair).restrict Qd:=by rw [Measure.volume_eq_prod];exact Measure.prod_restrict ..
  have im:flip '' Qd=Qd:=by ext x;constructor;rintro ⟨u,h,rfl⟩;exact good h;intro h;exact ⟨flip x,good h,twice h.1⟩
  have inj:Set.InjOn flip Qd:=by intro a ha b hb e;simpa only [twice ha.1,twice hb.1] using congrArg flip e
  have R:=integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (s:=Qd) (f:=flip) (f':=J)
    (measurableSet_Ioi.prod measurableSet_Ioi) (fun _ h=>(flip_deriv h.1).hasFDerivWithinAt) inj (g:=f)
  rw [im] at R
  unfold IntegrableOn at R;rw [←hp] at R
  apply (R.mp hi).congr
  filter_upwards [uv_positive] with u h;rw [flip_det h.1,smul_eq_mul]
end AdS5CFT4.Protected.MultipletCross
#print axioms AdS5CFT4.Protected.MultipletCross.change_cross
