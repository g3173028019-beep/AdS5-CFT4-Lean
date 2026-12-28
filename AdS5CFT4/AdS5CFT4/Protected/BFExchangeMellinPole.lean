import AdS5CFT4.Protected.BFExchangeMellinInverse

/-! # A real separated Witten exchange produces a rational, not polynomial, amplitude
For each real s>1, t>0, s+t<2 one actual convergent integral gives a
simple (s−1)⁻¹ factor, with bare residue π²/8. This is only the individual
BF scalar channel. Full IIB requires its tensorial cubic coefficient and
the vector, graviton, other exchanges and contact completion. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.BFExchange
open Real MeasureTheory Set Filter Contact Four Mellin
open scoped Topology

def inverseTransform (b:Strip) := ∫ uv:Pair,uv.1^(b.s-1)*uv.2^(b.t-1)*invProfile b.d uv.1 uv.2 ∂pairs

theorem inverse_mellin (b:Strip) (hs:1<b.s) :
    inverseTransform b=((2*b.d-1)/(b.s-1))*transform b := by
  let k:=(2*b.d-1)/(b.s-1)
  have hk:0<k:=div_pos (by linarith [b.sum_lt,b.ht]) (by linarith)
  have H:=rectangular_weights b
  have ee:(fun a=>∫ uv,invWeights b a uv ∂pairs) =ᵐ[triples] fun a=>k*∫ uv,weights b a uv ∂pairs := by
    filter_upwards [cone_ae,H.prod_right_ae] with a ha hi using (inv_pair b hs ha hi).2
  have M:Integrable (Function.uncurry (invWeights b)) (triples.prod pairs) := by
    apply (integrable_prod_iff (by unfold Function.uncurry invWeights weights fraction shape Q;fun_prop)).mpr
    constructor
    · filter_upwards [cone_ae,H.prod_right_ae] with a ha hi using (inv_pair b hs ha hi).1
    · apply (H.integral_prod_left.const_mul k).congr
      filter_upwards [cone_ae,ee] with a ha e
      change k*(∫ uv,weights b a uv ∂pairs)=∫ uv,‖invWeights b a uv‖ ∂pairs
      rw [←e];apply integral_congr_ae
      filter_upwards [uv_positive] with uv h
      have y:0<a.1:=ha.1;have z:0<a.2.1:=ha.2.1;have x:0<a.2.2:=ha.2.2;obtain ⟨u,v⟩:=h
      rw [Real.norm_of_nonneg];unfold invWeights;apply mul_nonneg (inv_pos.mpr (ratios_bound u v ha).1).le
      unfold weights shape Q;positivity
  have read (uv:Pair):uv.1^(b.s-1)*uv.2^(b.t-1)*invProfile b.d uv.1 uv.2=(∫ a,invWeights b a uv ∂triples) := by
    rw [invProfile,←integral_const_mul];apply integral_congr_ae;filter_upwards with a;unfold invWeights weights;ring
  unfold inverseTransform transform;simp_rw [read,weight_read]
  rw [←integral_integral_swap M,←integral_integral_swap H,←integral_const_mul];exact integral_congr_ae ee

def barePole (s:ℝ) := π^2/(8*(s-1))

theorem exchange_pole (b:Strip) (hd:b.d=2) (hs:1<b.s) :
    (∫ uv:Pair,uv.1^(b.s-1)*uv.2^(b.t-1)*(π^2/4*invProfile 2 uv.1 uv.2) ∂pairs)=
      barePole b.s*(Gamma b.s^2*Gamma b.t^2*Gamma b.k^2) := by
  have eq (uv:Pair):uv.1^(b.s-1)*uv.2^(b.t-1)*(π^2/4*invProfile 2 uv.1 uv.2)=
      π^2/4*(uv.1^(b.s-1)*uv.2^(b.t-1)*invProfile b.d uv.1 uv.2) := by rw [hd];ring
  simp_rw [eq];rw [integral_const_mul];change π^2/4*inverseTransform b=_
  rw [inverse_mellin b hs,real_mellin,hd,barePole]
  norm_num [Real.Gamma_nat_eq_factorial];field_simp [show b.s-1≠0 by linarith] <;> ring

theorem residue : Tendsto (fun s:ℝ=>(s-1)*barePole s) (𝓝[>] 1) (𝓝 (π^2/8)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 1<s at hs;unfold barePole;field_simp [show s-1≠0 by linarith]

end AdS5CFT4.Protected.Witten.BFExchange
#print axioms AdS5CFT4.Protected.Witten.BFExchange.exchange_pole
#print axioms AdS5CFT4.Protected.Witten.BFExchange.residue
