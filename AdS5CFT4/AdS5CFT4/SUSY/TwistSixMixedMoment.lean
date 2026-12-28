import AdS5CFT4.SUSY.OneLoopTwistCut

/-! # Twist six: unitarity needs the O₂O₂↔O₃O₃ tree amplitude
Use the independently extracted free and tree projected coefficients
in Aprile et al., arXiv:1706.08456, (126),(130),(132). They are inputs
in their published normalization, not inferred from the twist-four cut.
We derive the weighted quantum moment and the loss in squaring only
the 2222 mean, without supplying any of the mixing eigenvectors. -/
noncomputable section
namespace AdS5CFT4.SUSY.MixedSix

/-- The common factorial in eq.(126) is stripped in all five entries.
l is a physical even nonnegative spin; the identities in fact hold at
every nonnegative integer. η is the source's O(a) half-shift, a=1/(4c). -/
def a2 (l:ℕ):ℝ:=2/5*(l+1:ℝ)*(l+8)
def a3 (l:ℕ):ℝ:=9/40*(l+1:ℝ)*(l+2)*(l+7)*(l+8)
def m22:ℝ:= -96
def m23:ℝ:=432
def m33 (l:ℕ):ℝ:= -54*((l:ℝ)^2+9*l+44)
def e₁ (l:ℕ):ℝ:= -240/((l+1:ℝ)*(l+2))
def e₂ (l:ℕ):ℝ:= -240/((l+7:ℝ)*(l+8))
def prob (l:ℕ):ℝ:=(l+2:ℝ)/(2*l+9)
def alt (l:ℕ):ℝ:=(l+7:ℝ)/(2*l+9)

theorem p2 (l:ℕ):0<a2 l:=by unfold a2;positivity
theorem p3 (l:ℕ):0<a3 l:=by unfold a3;positivity
theorem ordered (l:ℕ):e₁ l<e₂ l:=by
  unfold e₁ e₂;apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [Nat.cast_nonneg (α:=ℝ) l]

/-- Two OPE vectors, and their two distinct as-yet unresolved dimensions. -/
structure Projection (l:ℕ) where
  u : ℝ
  v : ℝ
  p : ℝ
  q : ℝ
  x : ℝ
  y : ℝ
  norm2 : u^2+v^2=a2 l
  norm3 : p^2+q^2=a3 l
  orth : u*p+v*q=0
  T22 : u^2*x+v^2*y=m22
  T33 : p^2*x+q^2*y=m33 l
  T23 : u*p*x+v*q*y=m23

def moment {l:ℕ}(s:Projection l):=s.u^2*s.x^2+s.v^2*s.y^2

theorem quantum {l:ℕ}(s:Projection l):
    moment s=m22^2/a2 l+m23^2/a3 l:=by
  have rel:s.u*s.p*(s.x-s.y)=m23:=by linear_combination s.T23-s.y*s.orth
  have det:(s.u*s.p)^2=(s.v*s.q)^2:=by linear_combination (s.u*s.p-s.v*s.q)*s.orth
  field_simp [(p2 l).ne',(p3 l).ne'];unfold moment
  rw [←s.norm2,←s.norm3,←s.T22,←rel]
  linear_combination -s.u^2*(s.x-s.y)^2*det

/-- Dimensionless ratio of the true 2222 cut to the square of the
2222 mean (all external normalizations and (126) cancel). -/
theorem missing {l:ℕ}(s:Projection l):
    moment s/(m22^2/a2 l)=1+36/((l+2:ℝ)*(l+7)):=by
  rw [quantum];unfold a2 a3 m22 m23;field_simp;ring
theorem strict {l:ℕ}(s:Projection l):m22^2/a2 l<moment s:=by
  rw [quantum];have H:0<m23^2/a3 l:=by unfold m23;positivity [p3 l]
  linarith

def characteristic (l:ℕ)(t:ℝ):=(m22-a2 l*t)*(m33 l-a3 l*t)-m23^2
theorem source_char (l:ℕ)(t:ℝ):characteristic l t=a2 l*a3 l*(t-e₁ l)*(t-e₂ l):=by
  unfold characteristic m22 m23 m33 a2 a3 e₁ e₂;field_simp;ring

theorem spectral_char {l:ℕ}(s:Projection l)(t:ℝ):
    characteristic l t=a2 l*a3 l*(t-s.x)*(t-s.y):=by
  have m:(s.u*s.p*(s.x-t)+s.v*s.q*(s.y-t))=m23:=by linear_combination s.T23-t*s.orth
  unfold characteristic;rw [←s.T22,←s.T33,←s.norm2,←s.norm3,←m]
  linear_combination -(t-s.x)*(t-s.y)*(s.u*s.p+s.v*s.q)*s.orth

/-- Both generalized eigenvalues are forced; no assumed OPE rotation
or square root of the mixing matrix is needed. -/
theorem spectrum {l:ℕ}(s:Projection l):
    (s.x=e₁ l ∧ s.y=e₂ l) ∨ (s.x=e₂ l ∧ s.y=e₁ l):=by
  have F(t:ℝ):(t-s.x)*(t-s.y)=(t-e₁ l)*(t-e₂ l):=by
    apply mul_left_cancel₀ (mul_ne_zero (p2 l).ne' (p3 l).ne')
    simpa only [←mul_assoc] using (spectral_char s t).symm.trans (source_char l t)
  have X:=F (e₁ l);have Y:=F (e₂ l)
  simp only [sub_self,zero_mul,mul_zero,mul_eq_zero,sub_eq_zero] at X Y
  have N: e₁ l≠e₂ l:=(ordered l).ne
  rcases X with X|X <;>rcases Y with Y|Y
  · exact False.elim (N (X.trans Y.symm))
  · exact Or.inl ⟨X.symm,Y.symm⟩
  · exact Or.inr ⟨Y.symm,X.symm⟩
  · exact False.elim (N (X.trans Y.symm))

theorem weighted_source (l:ℕ):prob l+alt l=1 ∧ a2 l*(prob l*e₁ l+alt l*e₂ l)=m22:=by
  unfold prob alt e₁ e₂ a2 m22;constructor <;>field_simp <;>ring

theorem weights {l:ℕ}(s:Projection l)(ord:s.x<s.y):
    s.u^2=a2 l*prob l ∧ s.v^2=a2 l*alt l:=by
  obtain ⟨X,Y⟩|⟨X,Y⟩:=spectrum s
  · have H:=weighted_source l
    have A:=s.norm2;have B:=s.T22;rw [X,Y] at B
    have I:(s.u^2-a2 l*prob l)*(e₁ l-e₂ l)=0:=by
      linear_combination B-e₂ l*A-H.2+a2 l*e₂ l*H.1
    have K:=sub_eq_zero.mp ((mul_eq_zero.mp I).resolve_right (sub_ne_zero.mpr (ordered l).ne))
    refine ⟨K,?_⟩;linear_combination A-K-a2 l*H.1
  · rw [X,Y] at ord;exact False.elim ((ordered l).not_gt ord)

#print axioms quantum
#print axioms missing
#print axioms weights
end AdS5CFT4.SUSY.MixedSix
