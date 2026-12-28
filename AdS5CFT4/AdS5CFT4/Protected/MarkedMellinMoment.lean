import AdS5CFT4.Protected.DerivativeCrossProfile
import AdS5CFT4.Protected.MellinRealTransform

/-! # Exact real Mellin of a marked Schwinger monomial
The density factor Uxy/Q is in (0,1), so the same absolute Fubini theorem
applies even before subtracting the two gradient terms. Its beta moment is
s/(2Δ) times the original six-Gamma moment. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open Real MeasureTheory Set Filter

theorem affine_beta {A B u v:ℝ} (hA:0<A) (hB:0<B) (hu:0<u) (hv:0<v) :
    (∫ r,r^(u-1)*(A+B*r)^(-(u+v)) ∂rayMeasure)=A^(-v)*B^(-u)*beta u v := by
  simpa only [mixedDen,add_comm v u,mul_comm B] using feynman hA hB hv hu

theorem tilted_beta {A B u D:ℝ} (hA:0<A) (hB:0<B) (hu:0<u) (hD:u<D) :
    (∫ r,(B*r/(A+B*r))*(r^(u-1)*(A+B*r)^(-D)) ∂rayMeasure)=
      (u/D)*(∫ r,r^(u-1)*(A+B*r)^(-D) ∂rayMeasure) := by
  have ar : ∀ᵐ r:ℝ ∂rayMeasure,0<r:=ae_restrict_mem measurableSet_Ioi
  have eq : (fun r=>(B*r/(A+B*r))*(r^(u-1)*(A+B*r)^(-D)))=ᵐ[rayMeasure]
     fun r=>B*(r^((u+1)-1)*(A+B*r)^(-((u+1)+(D-u)))) := by
    filter_upwards [ar] with r hr
    have hz:0<A+B*r:=by positivity
    rw [add_sub_cancel_right,show -((u+1)+(D-u))= -D-1 by ring,rpow_sub_one hz.ne',rpow_sub_one hr.ne']
    field_simp [hr.ne',hz.ne'] <;> ring
  rw [integral_congr_ae eq, integral_const_mul,affine_beta hA hB (by linarith) (by linarith)]
  have ee:=affine_beta hA hB hu (show 0<D-u by linarith)
  rw [show u+(D-u)=D by ring] at ee
  rw [ee,beta,beta,show (u+1)+(D-u)=D+1 by ring,show u+(D-u)=D by ring,
    Gamma_add_one hu.ne',Gamma_add_one (show D≠0 by linarith),
    show -(u+1)= -u-1 by ring,rpow_sub_one hB.ne']
  field_simp [hB.ne',show D≠0 by linarith,(Gamma_pos_of_pos (show 0<D by linarith)).ne'] <;> ring

def tilted (b:Strip) (a:Shape) (uv:Pair) := fraction uv.1 uv.2 a*weights b a uv

lemma ratios_bound {u v:ℝ} (hu:0<u) (hv:0<v) {a:Shape} (ha:a∈cone) :
    0<fraction u v a ∧ fraction u v a≤1 := by
  have x:0<a.2.2:=ha.2.2;have y:0<a.1:=ha.1;have z:0<a.2.1:=ha.2.1
  unfold fraction Q;constructor
  · positivity
  · apply (div_le_one (by positivity)).mpr;nlinarith only [mul_pos hv x,mul_pos x z,mul_pos y z,y,z]

lemma uv_positive : ∀ᵐ p:Pair ∂pairs,0<p.1∧0<p.2 := by
  have ar:∀ᵐ r:ℝ ∂rayMeasure,0<r:=ae_restrict_mem measurableSet_Ioi
  exact (Measure.quasiMeasurePreserving_fst.ae ar).and (Measure.quasiMeasurePreserving_snd.ae ar)

theorem tilted_integrable (b:Strip) : Integrable (Function.uncurry (tilted b)) (triples.prod pairs) := by
  apply (rectangular_weights b).norm.mono' (by unfold Function.uncurry tilted weights shape fraction Q;fun_prop)
  have hr := (Measure.quasiMeasurePreserving_fst (μ:=triples) (ν:=pairs)).ae cone_ae
  have hp := (Measure.quasiMeasurePreserving_snd (μ:=triples) (ν:=pairs)).ae uv_positive
  filter_upwards [hr,hp] with q ha hq
  obtain ⟨hr0,hr1⟩:=ratios_bound hq.1 hq.2 ha
  change ‖fraction q.2.1 q.2.2 q.1*weights b q.1 q.2‖≤‖weights b q.1 q.2‖
  rw [norm_mul,Real.norm_of_nonneg hr0.le];simpa using mul_le_mul_of_nonneg_right hr1 (norm_nonneg (weights b q.1 q.2))

lemma fixedV (b:Strip) {a:Shape} (ha:a∈cone) {v:ℝ} (hv:0<v) :
    (∫ u,tilted b a (u,v) ∂rayMeasure)=(b.s/(2*b.d))*(∫ u,weights b a (u,v) ∂rayMeasure) := by
  let x:=a.2.2;let y:=a.1;let z:=a.2.1
  have hx:0<x:=ha.2.2;have hy:0<y:=ha.1;have hz:0<z:=ha.2.1
  let A:=v*x+x*z+y*z+y+z
  let B:=x*y
  let K:=v^(b.t-1)*(x^(b.d-1)*y^(b.d-1)*z^(b.d-1))
  have H:0<A:=by unfold A;positivity
  have C:0<B:=mul_pos hx hy
  have E (u:ℝ) : Q u v x y z=A+B*u:=by unfold Q A B;ring
  have O (u:ℝ) : weights b a (u,v)=K*(u^(b.s-1)*(A+B*u)^(-(2*b.d))) := by
    unfold weights shape;change u^(b.s-1)*v^(b.t-1)*(x^(b.d-1)*y^(b.d-1)*z^(b.d-1)*Q u v x y z^(-2*b.d))=_
    rw [E];unfold K;rw [show -2*b.d= -(2*b.d) by ring];ring
  have M (u:ℝ) : tilted b a (u,v)=K*(B*u/(A+B*u)*(u^(b.s-1)*(A+B*u)^(-(2*b.d)))) := by
    rw [tilted,O,fraction];change u*x*y/Q u v x y z*_=_
    rw [E];unfold B;ring
  simp_rw [M,O];rw [integral_const_mul,integral_const_mul,tilted_beta H C b.hs (by linarith [b.hs,b.ht,b.hd,b.sum_lt])];ring

def firstTransform (b:Strip) := ∫ uv:Pair,uv.1^(b.s-1)*uv.2^(b.t-1)*firstProfile b.d uv.1 uv.2 ∂pairs

lemma first_read (b:Strip) (uv:Pair) :
    uv.1^(b.s-1)*uv.2^(b.t-1)*firstProfile b.d uv.1 uv.2=(∫ a,tilted b a uv ∂triples) := by
  rw [firstProfile,←integral_const_mul];apply integral_congr_ae;filter_upwards with a;unfold tilted weights;ring

lemma weight_read (b:Strip) (uv:Pair) :
    uv.1^(b.s-1)*uv.2^(b.t-1)*profile b.d uv.1 uv.2=(∫ a,weights b a uv ∂triples) := by
  rw [profile,←integral_const_mul];rfl

theorem first_mellin (b:Strip) : firstTransform b=(b.s/(2*b.d))*transform b := by
  have H:=rectangular_weights b;have M:=tilted_integrable b
  unfold firstTransform transform;simp_rw [first_read,weight_read]
  rw [←integral_integral_swap M,←integral_integral_swap H,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [cone_ae,H.prod_right_ae,M.prod_right_ae] with a ha h m
  change (∫ uv,tilted b a uv ∂pairs)=_*(∫ uv,weights b a uv ∂pairs)
  rw [integral_prod_symm (tilted b a) m,integral_prod_symm (weights b a) h,←integral_const_mul]
  exact integral_congr_ae ((ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).mono
    (fun _ hv=>fixedV b ha hv))

end AdS5CFT4.Protected.Witten.Contact.Four.Mellin
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.Mellin.first_mellin
