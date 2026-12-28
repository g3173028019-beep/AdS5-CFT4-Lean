import AdS5CFT4.Protected.GravitonStressVertex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-! # The true scalar action supplies its Einstein four-point normalization
The perturbing metric is finite and rank one. Inverse and determinant are
computed from the actual five by five frame matrix. Differentiating the
original matter kinetic and volume factors at zero gives exactly one half
of the second stress contraction, including its massive trace term. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real Filter VectorExchange Matrix
open scoped Topology
def rankM (c:ℝ) (d:P):Matrix I I ℝ:=vecMulVec (fun i=>c*d i) d
def block (c:ℝ) (d:P):Matrix I I ℝ:=1+rankM c d
lemma det_block (c:ℝ) (d:P):(block c d).det=1+c*inner5 d d:=by
  unfold block rankM;rw [Matrix.vecMulVec_eq Unit,Matrix.det_one_add_replicateCol_mul_replicateRow];unfold dotProduct inner5;rw [Finset.mul_sum];congr 1;apply Finset.sum_congr rfl;intro;intro;ring
lemma ranked_prod (c g:ℝ) (d:P):rankM c d*rankM g d=rankM (c*g*inner5 d d) d:=by
  ext i j;simp only [Matrix.mul_apply,rankM,vecMulVec_apply,inner5]
  trans ∑ k:I,c*g*d i*d j*(d k*d k)
  · apply Finset.sum_congr rfl;intro;intro;ring
  · rw [←Finset.mul_sum];ring
lemma inv_block (c:ℝ) (d:P) (ne:1+c*inner5 d d≠0):(block c d)⁻¹=block (-c/(1+c*inner5 d d)) d:=by
  apply Matrix.inv_eq_right_inv;unfold block;simp only [add_mul,mul_add,one_mul,mul_one,ranked_prod]
  ext i j;simp only [Matrix.add_apply,rankM,vecMulVec_apply];field_simp [ne] <;> ring
def qform (m:Matrix I I ℝ) (v w:P):=∑ i:I,∑ j:I,v i*m i j*w j
lemma form_one (v w:P):qform 1 v w=inner5 v w:=by simp [qform,inner5,Matrix.one_apply,mul_ite,ite_mul,eq_comm]
lemma form_rank (c:ℝ) (d v w:P):qform (rankM c d) v w=c*(inner5 d v*inner5 d w):=by
  unfold qform inner5;rw [Finset.sum_mul,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;simp [rankM,vecMulVec_apply];ring
lemma form_block (c:ℝ) (d v w:P):qform (block c d) v w=inner5 v w+c*(inner5 d v*inner5 d w):=by
  rw [←form_rank,←form_one];unfold block qform;simp only [Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
/-- Negative Euclidean cross action density for two *distinct* external legs. -/
def matterW (a b c e p:P) (η:ℝ):=
  let g:=block (η*H b e p) (D b e p);
  -sqrt (Matrix.det g)*(qform g⁻¹ (legG a p) (legG c p)-4*(S a c p)^2)
theorem action_vertex (a b c e p:P):HasDerivAt (matterW a b c e p) (vtx a b c e p/2) 0:=by
  let d:=D b e p;let h:=H b e p;let r:=inner5 d d
  let u:=inner5 d (legG a p)*inner5 d (legG c p);let l:=lagPair a c p
  let A:=fun t:ℝ=>1+t*h*r
  have A0:A 0=1:=by simp [A]
  have ar:HasDerivAt A (h*r) 0:=by simpa [A,mul_assoc] using (((hasDerivAt_id (0:ℝ)).mul_const (h*r)).const_add 1)
  have ne:A 0≠0:=A0 ▸ one_ne_zero
  have eq:matterW a b c e p=ᶠ[𝓝 0] fun t=> -sqrt (A t)*(l+(-t*h/A t)*u):=by
    filter_upwards [ar.continuousAt.eventually_ne ne] with t ht
    dsimp only [matterW];rw [det_block,inv_block _ _ ht,form_block];dsimp [A,l,u,r,h,d,lagPair];ring
  have D:=((ar.sqrt ne).neg).mul ( (hasDerivAt_const (0:ℝ) l).add (((((hasDerivAt_id (0:ℝ)).neg.mul_const h).div ar ne).mul_const u)))
  apply (D.congr_of_eventuallyEq eq).congr_deriv;rw [vertex_contraction];simp [A0] 
  dsimp [l,u,r,h,d];ring
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.action_vertex
