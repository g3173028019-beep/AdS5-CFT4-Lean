import AdS5CFT4.Localization.TwistedBetheShearCharacter
/-! True Fourier completeness of the sheared standard root grid.
The horizontal sum projects a₁=b₁ first; only then does the vertical
twist cancel, and the remaining true primitive sum projects a₂=b₂.
No unverified character-table orthogonality is substituted. -/
noncomputable section
open Complex Matrix Finset AddChar ZMod
namespace AdS5CFT4.Localization.TwistedBethe
open DefectIndexTheta
variable {m n:ℕ}[NeZero m][NeZero n]
abbrev GSF:=GridGroup m n

theorem shear_orthogonal (r:ℕ)(a b:GSF (m:=m) (n:=n)):
    (∑p:GSF (m:=m) (n:=n),(shearCharacter r b p)⁻¹*shearCharacter r a p)=
      if a=b then (m:ℂ)*(n:ℂ) else 0:=by
  simp_rw [shear_ratio]
  rw [Fintype.sum_prod_type_right]
  -- At fixed vertical coordinate the horizontal sum is a genuine cyclic Fourier projection.
  have E:(∑y:ZMod n,∑x:ZMod m,stdAddChar ((a.1-b.1)*x)*
      exp2 (verticalPhase r a (x,y)-verticalPhase r b (x,y)))=
      ∑y:ZMod n,(if a.1=b.1 then (m:ℂ) else 0)*
      exp2 (verticalPhase r a (0,y)-verticalPhase r b (0,y)):=by
    apply sum_congr rfl;intro y _
    have H:∀x:ZMod m,verticalPhase r a (x,y)-verticalPhase r b (x,y)=
      verticalPhase r a (0,y)-verticalPhase r b (0,y):=fun _↦rfl
    simp_rw [H,←sum_mul,one_char_sum,sub_eq_zero]
  rw [E]
  by_cases H:a.1=b.1
  · simp only [if_pos H]
    simp_rw [vertical_ratio r a b _ H]
    rw [←mul_sum,one_char_sum]
    simp only [sub_eq_zero]
    by_cases J:a.2=b.2
    · have V:a=b:=Prod.ext H J
      simp [V]
    · have V:a≠b:=fun A↦J (congrArg Prod.snd A)
      simp [J,V]
  · have V:a≠b:=fun A↦H (congrArg Prod.fst A)
    simp [H,V]

theorem shear_char_sum (r:ℕ)(a:GSF (m:=m) (n:=n)):
    (∑p:GSF (m:=m) (n:=n),shearCharacter r a p)=if a=0 then (m:ℂ)*(n:ℂ) else 0:=by
  simpa [shear_zero] using shear_orthogonal r a 0

def shearF(r:ℕ):Matrix (GSF (m:=m) (n:=n)) (GSF (m:=m) (n:=n)) ℂ:=fun p a↦shearCharacter r a p
def shearIF(r:ℕ):Matrix (GSF (m:=m) (n:=n)) (GSF (m:=m) (n:=n)) ℂ:=fun a p↦(shearCharacter r a p)⁻¹/((m:ℂ)*(n:ℂ))

theorem shear_inverse_left (r:ℕ):
    shearIF (m:=m) (n:=n) r*shearF r=1:=by
  ext a b
  rw [Matrix.mul_apply]
  unfold shearIF shearF
  have E:∀p:GSF (m:=m) (n:=n),(shearCharacter r a p)⁻¹/((m:ℂ)*(n:ℂ))*shearCharacter r b p=
    ((shearCharacter r a p)⁻¹*shearCharacter r b p)/((m:ℂ)*(n:ℂ)):=by intro p;ring
  simp_rw [E]
  rw [←sum_div,shear_orthogonal]
  have D:(m:ℂ)*(n:ℂ)≠0:=mul_ne_zero (by exact_mod_cast NeZero.ne m) (by exact_mod_cast NeZero.ne n)
  by_cases H:a=b
  · subst b;simp [D]
  · simp [H,Ne.symm H]
theorem shear_inverse_right (r:ℕ):
    shearF (m:=m) (n:=n) r*shearIF r=1:=by
  have H:=shear_inverse_left (m:=m) (n:=n) r
  have I:=congrArg Matrix.det H
  rw [Matrix.det_mul,Matrix.det_one] at I
  have D:(shearF (m:=m) (n:=n) r).det≠0:=by
    intro Z;rw [Z,mul_zero] at I;exact zero_ne_one I
  rw [←Matrix.inv_eq_left_inv H]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr D)

#print axioms shear_orthogonal
#print axioms shear_inverse_left
#print axioms shear_inverse_right
end AdS5CFT4.Localization.TwistedBethe
