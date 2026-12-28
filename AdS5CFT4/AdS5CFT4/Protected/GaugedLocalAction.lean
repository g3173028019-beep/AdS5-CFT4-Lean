import AdS5CFT4.Protected.GaugedRankFour
import AdS5CFT4.Protected.GaugedTreeUnits
import AdS5CFT4.Protected.MultipletLocalBulk
/-! # On-shell quartic polynomial from the ungauged-source 20′ sector of the original 5d action
Euclidean W=-S gives -V₄ and +Tr[X,dX]²/48. Two complementary choices
of differentiated legs contribute in each channel. Equality uses the
mass shell s+t+k=2, not an off-shell equality of interaction Lagrangians. -/
noncomputable section
namespace AdS5CFT4.Protected.GaugedScalar.Quartic
set_option backward.isDefEq.respectTransparency false
open BigOperators Matrix Real Polynomial MeasureTheory
open StressWick Witten Witten.Contact.Four Witten.Contact.Four.Mellin MultipletCross MultipletWard Coupling
def V4 (a b c d:Y):ℂ:=(Marks.potentialFour (Marks.sources a b c d)).coeff 156
def D4 (a b c d:Y):ℂ:=(Marks.commFour (Marks.front a b) (Marks.back c d)).coeff 156
def P4 (u v w:ℂ):=(10/3:ℂ)*(u*v+u*w+v*w)-(u^2+v^2+w^2)
def J4 (u v w:ℂ):=8*v*w-4*u*(v+w)
theorem mark_values (a b c d:Y):
    let u:=Marks.p0 a b c d;let v:=Marks.p1 a b c d;let w:=Marks.p2 a b c d
    V4 a b c d=P4 u v w ∧ D4 a b c d=J4 u v w ∧
    D4 a d c b=J4 w v u ∧ D4 a c b d=J4 v u w:=by
  dsimp only;constructor
  · exact Marks.potential_read ..
  constructor
  · exact Marks.gradient_read ..
  constructor <;> rw [D4,Marks.gradient_read] <;> unfold J4 Marks.p0 Marks.p1 Marks.p2 <;>
    simp only [Marks.pol_sym d b,Marks.pol_sym d c,Marks.pol_sym c b] <;> ring
def dPoly (s:ℂ):=4-4*s
def contracted (a b c d:Y) (s t k:ℂ):=
  -V4 a b c d+(1/24:ℂ)*(D4 a b c d*dPoly s+D4 a d c b*dPoly t+D4 a c b d*dPoly k)
theorem action_polynomial (a b c d:Y) (h:pol a b*pol c d≠0) (s t k:ℂ) (st:s+t+k=2):
    4*contracted a b c d s t k/(pol a b*pol c d)^2=
    localTerm s t k (sigma a b c d) (tau a b c d):=by
  rcases mark_values a b c d with ⟨P,S,T,K⟩
  rw [contracted,P,S,T,K]
  unfold localTerm P4 J4 dPoly Marks.p0 Marks.p1 Marks.p2 sigma tau
  have kk:k=2-s-t:=by linear_combination st
  rw [kk];field_simp [left_ne_zero_of_mul h,right_ne_zero_of_mul h];ring
def shape (a b c d:Y) (uv:Pair):ℂ:= -V4 a b c d*(DProfile 2 uv:ℂ)+
  (1/24:ℂ)*(D4 a b c d*(dProfile 2 uv:ℂ)+D4 a d c b*(tProfile 2 uv:ℂ)+D4 a c b d*(kProfile 2 uv:ℂ))
theorem original_shape_moment (b:Strip) (hd:b.d=2) (a c e f:Y):
    (∫ uv,(weight b.s b.t uv:ℂ)*shape a c e f uv ∂pairs)=
      contracted a c e f b.s b.t b.k*(π^2/2:ℝ)*(gammaW b:ℂ):=by
  let X (F:Pair→ℝ) (uv:Pair):ℂ:=((weight b.s b.t uv*F uv:ℝ):ℂ)
  have E (uv:Pair):(weight b.s b.t uv:ℂ)*shape a c e f uv=
    (-V4 a c e f)*X (DProfile b.d) uv+(1/24:ℂ)*(D4 a c e f*X (dProfile b.d) uv+
    D4 a f e c*X (tProfile b.d) uv+D4 a e c f*X (kProfile b.d) uv):=by unfold shape X;rw [hd];push_cast;ring
  have J0:=((zero_L1 b).ofReal (𝕜:=ℂ)).const_mul (-V4 a c e f)
  have J1:=((d_L1 b).ofReal (𝕜:=ℂ)).const_mul (D4 a c e f)
  have J2:=((t_L1 b).ofReal (𝕜:=ℂ)).const_mul (D4 a f e c)
  have J3:=((k_L1 b).ofReal (𝕜:=ℂ)).const_mul (D4 a e c f)
  have i4:=integral_add J0 (((J1.add J2).add J3).const_mul (1/24:ℂ))
  have i3:=integral_add (J1.add J2) J3;have i2:=integral_add J1 J2
  simp only [Pi.add_apply,RCLike.ofReal_eq_complex_ofReal] at i4 i3 i2
  simp_rw [E];unfold X;rw [i4,integral_const_mul,integral_const_mul,i3,i2,integral_const_mul,integral_const_mul,integral_const_mul]
  have z:(∫ uv,weight b.s b.t uv*DProfile b.d uv ∂pairs)=amplitude b.d*gammaW b:=constant_contact b
  have s:(∫ uv,weight b.s b.t uv*dProfile b.d uv ∂pairs)=pairPolynomial b.d b.s*amplitude b.d*gammaW b:=derivative_mellin b
  simp_rw [integral_complex_ofReal];rw [z,s,t_moment,k_moment,hd,bf_amplitude,bf_amplitude,bf_amplitude]
  have A:amplitude 2=π^2/2:=by unfold amplitude;norm_num [Gamma_two]
  rw [A];push_cast;unfold contracted dPoly;ring
end AdS5CFT4.Protected.GaugedScalar.Quartic
#print axioms AdS5CFT4.Protected.GaugedScalar.Quartic.action_polynomial
#print axioms AdS5CFT4.Protected.GaugedScalar.Quartic.original_shape_moment
