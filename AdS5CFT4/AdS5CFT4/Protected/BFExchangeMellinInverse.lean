import AdS5CFT4.Protected.BFExchangeCrossShape
import AdS5CFT4.Protected.MarkedMellinMoment

/-! # Reciprocal Schwinger monomial: direct positive-strip Mellin integral
The exchanged normalizable mode requires s>1 (versus s>0 for a contact).
The first Gamma recurrence at this new edge gives a genuine simple pole;
the regular Mellin kernel is never evaluated at its divergent endpoint. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real MeasureTheory Set Filter Contact Four Mellin
theorem reciprocal_beta {A B u D:ℝ} (hA:0<A) (hB:0<B) (hu:1<u) (hd:u<D) :
    (∫ r,(B*r/(A+B*r))⁻¹*(r^(u-1)*(A+B*r)^(-D)) ∂rayMeasure)=
      ((D-1)/(u-1))*(∫ r,r^(u-1)*(A+B*r)^(-D) ∂rayMeasure) := by
  let I:=fun r:ℝ=>r^(u-1)*(A+B*r)^(-D)
  let J:=fun r:ℝ=>r^((u-1)-1)*(A+B*r)^(-(D-1))
  have ar : ∀ᵐ r:ℝ ∂rayMeasure,0<r:=ae_restrict_mem measurableSet_Ioi
  have E {r:ℝ} (hr:0<r): (B*r/(A+B*r))*J r=B*I r := by
    have q:0<A+B*r:=by positivity
    unfold J I;rw [rpow_sub_one hr.ne',show -(D-1)= -D+1 by ring,rpow_add_one q.ne']
    field_simp [hr.ne',q.ne'] <;> ring
  have E2 {r:ℝ} (hr:0<r): (B*r/(A+B*r))⁻¹*I r=B⁻¹*J r := by
    have e:=E hr
    have q:0<A+B*r:=by positivity
    field_simp [hB.ne',hr.ne',q.ne'] at e ⊢ <;> linear_combination -e
  have h:=tilted_beta hA hB (show 0<u-1 by linarith) (show u-1<D-1 by linarith)
  change (∫ r,(B*r/(A+B*r))*J r ∂rayMeasure)=_*(∫ r,J r ∂rayMeasure) at h
  rw [integral_congr_ae (ar.mono fun _ hr=>E hr),integral_const_mul] at h
  change (∫ r,(B*r/(A+B*r))⁻¹*I r ∂rayMeasure)=_*∫ r,I r ∂rayMeasure
  rw [integral_congr_ae (ar.mono fun _ hr=>E2 hr),integral_const_mul]
  field_simp [hB.ne',show u-1≠0 by linarith,show D-1≠0 by linarith] at h ⊢
  linear_combination -h

def invWeights (b:Strip) (a:Shape) (uv:Pair):=(fraction uv.1 uv.2 a)⁻¹*weights b a uv

/-- Exact single Mellin integral and strict positivity of its unweighted comparator. -/
lemma inv_fixedV (b:Strip) (hs:1<b.s) {a:Shape} (ha:a∈cone) {v:ℝ} (hv:0<v) :
    (∫ u,invWeights b a (u,v) ∂rayMeasure)=((2*b.d-1)/(b.s-1))*(∫ u,weights b a (u,v) ∂rayMeasure) ∧
    0<(∫ u,weights b a (u,v) ∂rayMeasure) := by
  let x:=a.2.2;let y:=a.1;let z:=a.2.1
  have hx:0<x:=ha.2.2;have hy:0<y:=ha.1;have hz:0<z:=ha.2.1
  let A:=v*x+x*z+y*z+y+z;let B:=x*y;let K:=v^(b.t-1)*(x^(b.d-1)*y^(b.d-1)*z^(b.d-1))
  have hA:0<A:=by unfold A;positivity
  have hB:0<B:=mul_pos hx hy
  have hK:0<K:=by unfold K;positivity
  have hD:b.s<2*b.d:=by linarith [b.hs,b.ht,b.hd,b.sum_lt]
  have E (u:ℝ):Q u v x y z=A+B*u:=by unfold Q A B;ring
  have O (u:ℝ):weights b a (u,v)=K*(u^(b.s-1)*(A+B*u)^(-(2*b.d))) := by
    unfold weights shape;change u^(b.s-1)*v^(b.t-1)*(x^(b.d-1)*y^(b.d-1)*z^(b.d-1)*Q u v x y z^(-2*b.d))=_
    rw [E];unfold K;rw [show -2*b.d= -(2*b.d) by ring];ring
  have M (u:ℝ):invWeights b a (u,v)=K*((B*u/(A+B*u))⁻¹*(u^(b.s-1)*(A+B*u)^(-(2*b.d)))) := by
    rw [invWeights,O,fraction];change (u*x*y/Q u v x y z)⁻¹*_=_
    rw [E,show u*x*y=B*u by unfold B;ring];ring
  simp_rw [M,O,integral_const_mul];constructor
  · rw [reciprocal_beta hA hB hs hD];ring
  · have A0:=affine_beta hA hB b.hs (show 0<2*b.d-b.s by linarith)
    rw [show b.s+(2*b.d-b.s)=2*b.d by ring] at A0
    rw [A0];apply mul_pos hK;exact mul_pos (mul_pos (rpow_pos_of_pos hA _) (rpow_pos_of_pos hB _)) (beta_pos b.hs (by linarith))

theorem inv_pair (b:Strip) (hs:1<b.s) {a:Shape} (ha:a∈cone) (h:Integrable (weights b a) pairs) :
    Integrable (invWeights b a) pairs ∧ (∫ uv,invWeights b a uv ∂pairs)=
      ((2*b.d-1)/(b.s-1))*(∫ uv,weights b a uv ∂pairs) := by
  let k:=(2*b.d-1)/(b.s-1)
  have hk:0<k:=div_pos (by linarith [b.sum_lt,b.ht]) (by linarith)
  have ar:∀ᵐ v:ℝ ∂rayMeasure,0<v:=ae_restrict_mem measurableSet_Ioi
  have y:0<a.1:=ha.1;have z:0<a.2.1:=ha.2.1;have x:0<a.2.2:=ha.2.2
  have pos {u v:ℝ} (hu:0<u) (hv:0<v):0<weights b a (u,v):=by unfold weights shape Q;positivity
  have ip {u v:ℝ} (hu:0<u) (hv:0<v): 0 < invWeights b a (u,v) :=
    mul_pos (inv_pos.mpr (ratios_bound hu hv ha).1) (pos hu hv)
  have I:Integrable (invWeights b a) pairs := by
    apply (integrable_prod_iff' (by unfold invWeights weights shape fraction Q;fun_prop)).mpr
    constructor
    · filter_upwards [ar] with v hv
      apply Integrable.of_integral_ne_zero
      rw [(inv_fixedV b hs ha hv).1]
      exact (mul_pos hk (inv_fixedV b hs ha hv).2).ne'
    · apply (h.integral_prod_right.const_mul k).congr
      filter_upwards [ar] with v hv
      change k* (∫ u,weights b a (u,v) ∂rayMeasure)=∫ u,‖invWeights b a (u,v)‖ ∂rayMeasure
      rw [←(inv_fixedV b hs ha hv).1]
      exact integral_congr_ae (ar.mono (fun _ hu=>(Real.norm_of_nonneg (ip hu hv).le).symm))
  refine ⟨I,?_⟩
  rw [integral_prod_symm _ I,integral_prod_symm _ h,←integral_const_mul]
  exact integral_congr_ae (ar.mono fun _ hv=>(inv_fixedV b hs ha hv).1)

end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.inv_pair
