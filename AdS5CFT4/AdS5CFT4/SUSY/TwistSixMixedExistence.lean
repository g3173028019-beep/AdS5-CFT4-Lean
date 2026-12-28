import AdS5CFT4.SUSY.TwistSixMixedMoment

/-! # Real spectral realization of the twist-six mixed-charge data
We do not assume that the six source constraints in (130),(132) are
consistent. Construct the real OPE vectors, check all entries including
the sign of the mixed 2233 projection, and deduce the positive variance
at every even spin. -/
noncomputable section
namespace AdS5CFT4.SUSY.MixedSix
open Real

theorem second_source (l:ℕ):a3 l*(alt l*e₁ l+prob l*e₂ l)=m33 l:=by
  unfold a3 alt prob e₁ e₂ m33;field_simp;ring
theorem off_square (l:ℕ):a2 l*a3 l*prob l*alt l*(e₂ l-e₁ l)^2=m23^2:=by
  unfold a3 a2 m23 prob alt e₁ e₂;field_simp;ring

def solution (l:ℕ):Projection l:=by
  let a:=sqrt (a2 l);let b:=sqrt (a3 l)
  let r:=sqrt (prob l);let s:=sqrt (alt l)
  have P:0<prob l:=by unfold prob;positivity
  have Q:0<alt l:=by unfold alt;positivity
  have A:a^2=a2 l:=sq_sqrt (p2 l).le
  have B:b^2=a3 l:=sq_sqrt (p3 l).le
  have R:r^2=prob l:=sq_sqrt P.le
  have S:s^2=alt l:=sq_sqrt Q.le
  have J:=weighted_source l
  refine ⟨-a*r,-a*s,b*s,-b*r,e₁ l,e₂ l,?_,?_,?_,?_,?_,?_⟩
  · simp only [mul_pow,even_two.neg_pow,A,R,S];linear_combination a2 l*J.1
  · simp only [mul_pow,even_two.neg_pow,B,R,S];linear_combination a3 l*J.1
  · ring
  · simp only [mul_pow,even_two.neg_pow,A,R,S];linear_combination J.2
  · simp only [mul_pow,even_two.neg_pow,B,R,S];linear_combination second_source l
  · calc _=a*b*r*s*(e₂ l-e₁ l):=by ring
         _=m23:=by
           apply (sq_eq_sq₀ (by dsimp [a,b,r,s];positivity [sub_pos.mpr (ordered l)]) (by norm_num [m23])).mp
           simp only [mul_pow,A,B,R,S];exact off_square l

/-- Absolute projected moment, i.e. source squared-OPE normalization
before restoring the common factorial (126). -/
theorem completed (l:ℕ):
   moment (solution l)=m22^2/a2 l+m23^2/a3 l ∧
   moment (solution l)/(m22^2/a2 l)=1+36/((l+2:ℝ)*(l+7)):=
   ⟨quantum _,missing _⟩

#print axioms solution
#print axioms completed
end AdS5CFT4.SUSY.MixedSix
