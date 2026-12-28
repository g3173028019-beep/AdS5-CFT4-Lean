import AdS5CFT4.Protected.MultipletCrossJacobian
import AdS5CFT4.Protected.DerivativeMellinAmplitude
/-! # Absolute signed contact Mellin moments in all three channels of one position profile
The external prefactor and Jacobian are handled on the actual positive
quadrant. Thus all three contact terms do share the common strip, unlike
the meromorphic sum of exchanged single-trace poles. -/
noncomputable section
namespace AdS5CFT4.Protected.MultipletCross
open Real Set Filter MeasureTheory
open Witten Witten.Contact Witten.Contact.Four Witten.Contact.Four.Mellin
def weight (s t:ℝ) (uv:Pair):=uv.1^(s-1)*uv.2^(t-1)
def dProfile (d:ℝ) (uv:Pair):=derivativeProfile d uv.1 uv.2
def DProfile (d:ℝ) (uv:Pair):=contactProfile d uv.1 uv.2
def tProfile (d:ℝ) (uv:Pair):=dProfile d uv.swap
def kProfile (d:ℝ) (uv:Pair):=uv.1^(-d)*dProfile d (flip uv)
def gammaW (b:Strip):=Gamma b.s^2*Gamma b.t^2*Gamma b.k^2
def turned (b:Strip):Strip:=⟨b.d,b.t,b.s,b.ht,b.hs,by linarith [b.sum_lt]⟩
def inverted (b:Strip):Strip:=⟨b.d,b.k,b.t,b.hk,b.ht,by unfold Strip.k;linarith [b.hs]⟩
lemma kt (b:Strip):(turned b).k=b.k:=by unfold Strip.k turned;dsimp;ring
lemma kk (b:Strip):(inverted b).k=b.s:=by unfold Strip.k inverted;dsimp [Strip.k];ring
lemma gamma_t (b:Strip):gammaW (turned b)=gammaW b:=by unfold gammaW;rw [kt];unfold turned;dsimp;ring
lemma gamma_k (b:Strip):gammaW (inverted b)=gammaW b:=by unfold gammaW;rw [kk];unfold inverted;dsimp;ring
lemma weight_swap (b:Strip) (u:Pair):weight b.s b.t u=weight b.t b.s u.swap:=by unfold weight;dsimp;ring
lemma weight_flip (b:Strip) {u:Pair} (h:0<u.1 ∧ 0<u.2):
    u.1⁻¹^3*weight b.k b.t (flip u)=weight b.s b.t u*u.1^(-b.d):=by
  unfold weight flip;dsimp only
  rw [mul_rpow h.2.le (inv_nonneg.mpr h.1.le),inv_rpow h.1.le,inv_rpow h.1.le]
  rw [←rpow_neg h.1.le,←rpow_neg h.1.le ,show u.1⁻¹^3=u.1^(-(3:ℝ)) by rw [rpow_neg h.1.le];norm_num [inv_pow]]
  rw [show u.1^(-(3:ℝ))*(u.1^(-(b.k-1))*(u.2^(b.t-1)*u.1^(-(b.t-1))))=
    u.1^(-(3:ℝ))*u.1^(-(b.k-1))*u.1^(-(b.t-1))*u.2^(b.t-1) by ring,
    ←rpow_add h.1,←rpow_add h.1,show -(3:ℝ)+ -(b.k-1)+ -(b.t-1)=(b.s-1)+(-b.d) by unfold Strip.k;ring,
    rpow_add h.1];ring
lemma d_L1 (b:Strip):Integrable (fun u=>weight b.s b.t u*dProfile b.d u) pairs:=by
  let I (u:Pair):=weight b.s b.t u*profile b.d u.1 u.2
  let K (u:Pair):=weight b.s b.t u*firstProfile b.d u.1 u.2
  have hi:Integrable I pairs:=(rectangular_weights b).integral_prod_right.congr (Eventually.of_forall (fun uv=>(weight_read b uv).symm))
  have hk:Integrable K pairs:=(tilted_integrable b).integral_prod_right.congr (Eventually.of_forall (fun uv=>(first_read b uv).symm))
  apply (((hi.const_mul (b.d^2)).sub (hk.const_mul (4*b.d*(2*b.d-2)))).const_mul (amplitude b.d*Gamma (2*b.d))).congr
  filter_upwards with u;dsimp [dProfile,derivativeProfile,I,K];ring
lemma zero_L1 (b:Strip):Integrable (fun u=>weight b.s b.t u*DProfile b.d u) pairs:=by
  have H:Integrable (fun uv:Pair=>weight b.s b.t uv*profile b.d uv.1 uv.2) pairs:=
    (rectangular_weights b).integral_prod_right.congr (Eventually.of_forall (fun uv=>(weight_read b uv).symm))
  apply (H.const_mul (amplitude b.d*Gamma (2*b.d))).congr
  filter_upwards with u;unfold DProfile contactProfile;ring
theorem t_moment (b:Strip):
    (∫ uv,weight b.s b.t uv*tProfile b.d uv ∂pairs)=pairPolynomial b.d b.t*amplitude b.d*gammaW b:=by
  have H:=integral_prod_swap (μ:=rayMeasure) (ν:=rayMeasure) (fun u:Pair=>weight b.t b.s u*dProfile b.d u)
  simp only [weight_swap b,tProfile];rw [H]
  exact (derivative_mellin (turned b)).trans (by change _*gammaW (turned b)=_;rw [gamma_t];rfl)
theorem k_moment (b:Strip):
    (∫ uv,weight b.s b.t uv*kProfile b.d uv ∂pairs)=pairPolynomial b.d b.k*amplitude b.d*gammaW b:=by
  have H:=change_cross (fun u=>weight b.k b.t u*dProfile b.d u)
  have E:(∫ u,weight b.s b.t u*kProfile b.d u ∂pairs)=(∫ u,weight b.k b.t u*dProfile b.d u ∂pairs):=by
    rw [H];apply integral_congr_ae;filter_upwards [uv_positive] with u h;unfold kProfile;rw [show u.1⁻¹^3*(weight b.k b.t (flip u)*dProfile b.d (flip u))=(u.1⁻¹^3*weight b.k b.t (flip u))*dProfile b.d (flip u) by ring,weight_flip b h];ring
  rw [E];exact (derivative_mellin (inverted b)).trans (by change _*gammaW (inverted b)=_;rw [gamma_k];rfl)
theorem k_L1 (b:Strip):Integrable (fun u=>weight b.s b.t u*kProfile b.d u) pairs:=by
  apply (change_L1 _ (d_L1 (inverted b))).congr
  filter_upwards [uv_positive] with u h
  change u.1⁻¹^3*(weight b.k b.t (flip u)*dProfile b.d (flip u))=_
  rw [←mul_assoc,weight_flip b h];unfold kProfile;ring
theorem t_L1 (b:Strip):Integrable (fun u=>weight b.s b.t u*tProfile b.d u) pairs:=by
  apply (d_L1 (turned b)).swap.congr
  filter_upwards with u;rw [weight_swap b u];rfl
end AdS5CFT4.Protected.MultipletCross
#print axioms AdS5CFT4.Protected.MultipletCross.k_moment
#print axioms AdS5CFT4.Protected.MultipletCross.t_moment
