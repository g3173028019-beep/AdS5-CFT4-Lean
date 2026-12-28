import AdS5CFT4.Protected.BFExchangeMellinPole
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Real positive five-variable scale for an exchanged spin-one numerator
The three projective coordinates and the two physical Mellin arguments
must transform together. The diagonal substitution has Jacobian q⁸; it
does not require complex contours, an inverse Mellin transform, or an
unjustified integration by parts on the boundary of a vertical strip. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorScale
open Real MeasureTheory Set Filter Contact Four Mellin BFExchange
open scoped Topology
abbrev Domain:=Shape×Pair
abbrev measure := triples.prod pairs
abbrev Support:=cone ×ˢ (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ))
lemma supportMeas:MeasurableSet Support:=cone_measurable.prod (measurableSet_Ioi.prod measurableSet_Ioi)
lemma supportAE:∀ᵐ w:Domain ∂measure,w∈Support:=
  (Measure.quasiMeasurePreserving_fst.ae cone_ae).and (Measure.quasiMeasurePreserving_snd.ae uv_positive)
private lemma supportMeasure:measure=volume.restrict Support:=by
  unfold measure Support
  rw [show pairs=(volume:Measure Pair).restrict (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) by
    rw [Measure.volume_eq_prod];exact Measure.prod_restrict ..,triple_restriction,Measure.prod_restrict];rfl

def stretch (q:ℝ) (w:Domain):Domain:=((q*w.1.1,(q^2*w.1.2.1,q⁻¹*w.1.2.2)),(q^2*w.2.1,q^4*w.2.2))
private def diag (q:ℝ):Domain→L[ℝ] Domain:=
  ((q • ContinuousLinearMap.id ℝ ℝ).prodMap (((q^2) • ContinuousLinearMap.id ℝ ℝ).prodMap
      (q⁻¹ • ContinuousLinearMap.id ℝ ℝ))).prodMap
    (((q^2) • ContinuousLinearMap.id ℝ ℝ).prodMap ((q^4) • ContinuousLinearMap.id ℝ ℝ))

theorem five_scale {q:ℝ} (hq:0<q) (f:Domain→ℝ) :
    (∫ w,f w ∂measure)=∫ w,q^8*f (stretch q w) ∂measure:=by
  let L:=diag q
  have val (w:Domain):L w=stretch q w:=rfl
  have detL:|L.toLinearMap.det|=q^8:=by
    unfold L diag
    change |LinearMap.det (LinearMap.prodMap
      (LinearMap.prodMap (q • (LinearMap.id:ℝ→ₗ[ℝ] ℝ)) (LinearMap.prodMap (q^2 • (LinearMap.id:ℝ→ₗ[ℝ] ℝ)) (q⁻¹ • (LinearMap.id:ℝ→ₗ[ℝ] ℝ))))
      (LinearMap.prodMap (q^2 • (LinearMap.id:ℝ→ₗ[ℝ] ℝ)) (q^4 • (LinearMap.id:ℝ→ₗ[ℝ] ℝ))))|=_
    simp [LinearMap.det_prodMap,LinearMap.det_smul,abs_of_pos hq]
    field_simp [hq.ne'] <;> ring
  have inv (w:Domain):stretch q⁻¹ (stretch q w)=w:=by
    rcases w with ⟨⟨y,z,x⟩,U,V⟩;unfold stretch;dsimp;congr 1 <;> ext <;> simp [hq.ne'] <;> field_simp [hq.ne']
  have hinj:Function.Injective L:=fun x y e=>by have H:=congrArg (stretch q⁻¹) e;simpa only [val,inv] using H
  have pos {r:ℝ} (pr:0<r) {w:Domain} (h:w∈Support):stretch r w∈Support:=by
    rcases h with ⟨⟨a,b,c⟩,d,e⟩;exact ⟨⟨mul_pos pr a,mul_pos (sq_pos_of_pos pr) b,mul_pos (inv_pos.mpr pr) c⟩,mul_pos (sq_pos_of_pos pr) d,mul_pos (pow_pos pr 4) e⟩
  have im:L '' Support=Support:=by
    ext w;constructor
    · rintro ⟨x,h,rfl⟩;exact pos hq h
    · intro h;refine ⟨stretch q⁻¹ w,pos (inv_pos.mpr hq) h,?_⟩
      apply hinj;rw [val];apply (fun H=>H) 
      change stretch q (stretch q (stretch q⁻¹ w))=stretch q w
      apply congrArg (stretch q)
      rcases w with ⟨⟨y,z,x⟩,U,V⟩;unfold stretch;dsimp;congr 1 <;> ext <;> simp [hq.ne'] <;> field_simp [hq.ne']
  letI : Measure.IsAddHaarMeasure (volume:Measure Pair):=by change Measure.IsAddHaarMeasure ((volume:Measure ℝ).prod (volume:Measure ℝ));infer_instance
  letI : Measure.IsAddHaarMeasure (volume:Measure Shape):=by change Measure.IsAddHaarMeasure ((volume:Measure ℝ).prod (volume:Measure Pair));infer_instance
  letI : Measure.IsAddHaarMeasure (volume:Measure Domain):=by change Measure.IsAddHaarMeasure ((volume:Measure Shape).prod (volume:Measure Pair));infer_instance
  have M:=integral_image_eq_integral_abs_det_fderiv_smul volume (s:=Support) (f:=L) (f':=fun _=>L)
    supportMeas (fun _ _=>L.hasFDerivAt.hasFDerivWithinAt) hinj.injOn f
  rw [im] at M;simpa only [supportMeasure,detL,smul_eq_mul,val] using M

end AdS5CFT4.Protected.Witten.VectorScale
#print axioms AdS5CFT4.Protected.Witten.VectorScale.five_scale
