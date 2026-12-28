import AdS5CFT4.Localization.TwistedBetheShearGrid
/-! Actual characters of the sheared standard grid. The extra phase
a r/m in the vertical direction is forced by the r-site horizontal
carry; the rectangular direct-product phase would miss it. -/
noncomputable section
open Complex Finset ZMod AddChar
namespace AdS5CFT4.Localization.TwistedBethe
open DefectIndexTheta
variable {m n:ℕ}[NeZero m][NeZero n]
abbrev GS:=GridGroup m n

def shearFrequency(r:ℕ)(a p:GS (m:=m) (n:=n)):ℂ:=
  (a.1.val:ℂ)*(p.1.val:ℂ)/(m:ℂ)+
    ((a.2.val:ℂ)+(a.1.val:ℂ)*(r:ℂ)/(m:ℂ))*(p.2.val:ℂ)/(n:ℂ)
def shearCharacter(r:ℕ)(a p:GS (m:=m) (n:=n)):ℂ:=exp2 (shearFrequency r a p)

theorem exp2_period (z:ℂ):exp2 (z+1)=exp2 z:=by rw [exp2_add,expOne,mul_one]
theorem exp2_remove_nat (z:ℂ)(k:ℕ):exp2 (z-(k:ℂ))=exp2 z:=by
  apply period_sub exp2 (k:ℂ) _
  intro w
  simpa only [mul_one] using period_nat exp2 1 exp2_period k w

theorem frequency_shift(r:ℕ)(a p g:GS (m:=m) (n:=n)):
    shearFrequency r a (shearedShift r p g)=shearFrequency r a p+shearFrequency r a g-
      ((a.1.val*horizontalCarry r p g+a.2.val*shearCarry p.2 g.2:ℕ):ℂ):=by
  unfold shearFrequency
  push_cast
  have H:=horizontal_identity r p g
  have V:=vertical_identity r p g
  linear_combination (a.1.val:ℂ)*H+((a.2.val:ℂ)+(a.1.val:ℂ)*(r:ℂ)/(m:ℂ))*V

theorem shear_character_shift(r:ℕ)(a p g:GS (m:=m) (n:=n)):
    shearCharacter r a (shearedShift r p g)=shearCharacter r a p*shearCharacter r a g:=by
  unfold shearCharacter
  rw [frequency_shift,exp2_remove_nat,exp2_add]

theorem actual_shear_eigen {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)(r:ℕ)(a p:GS (m:=m) (n:=n)):
    lap τ δ (shearedGrid τ r) (shearCharacter r a) p=
      (∑g,L τ δ (shearedPoint τ r g)*(1-shearCharacter r a g))*shearCharacter r a p:=by
  rw [actual_sheared_convolution T δ B r,Finset.sum_mul]
  apply sum_congr rfl;intro g _
  rw [shear_character_shift]
  ring

theorem primitive_formula {k:ℕ}[NeZero k](x y:ZMod k):
    exp2 ((x.val:ℂ)*(y.val:ℂ)/(k:ℂ))=stdAddChar (x*y):=by
  have H:=ZMod.stdAddChar_coe (N:=k) ((x.val:ℤ)*(y.val:ℤ))
  push_cast at H
  simp only [ZMod.natCast_zmod_val] at H
  unfold exp2
  rw [H]
  congr 1;ring

def verticalPhase (r:ℕ)(a p:GS (m:=m) (n:=n)):ℂ:=
  ((a.2.val:ℂ)+(a.1.val:ℂ)*(r:ℂ)/(m:ℂ))*(p.2.val:ℂ)/(n:ℂ)

theorem shear_factor(r:ℕ)(a p:GS (m:=m) (n:=n)):
    shearCharacter r a p=stdAddChar (a.1*p.1)*exp2 (verticalPhase r a p):=by
  unfold shearCharacter shearFrequency verticalPhase
  rw [exp2_add,primitive_formula]
theorem shear_char_nonzero(r:ℕ)(a p:GS (m:=m) (n:=n)):shearCharacter r a p≠0:=exp2_ne _
theorem shear_zero(r:ℕ)(p:GS (m:=m) (n:=n)):shearCharacter r 0 p=1:=by
  unfold shearCharacter shearFrequency
  simp [ZMod.val_zero,expZero]

theorem shear_ratio(r:ℕ)(a b p:GS (m:=m) (n:=n)):
    (shearCharacter r b p)⁻¹*shearCharacter r a p=
      stdAddChar ((a.1-b.1)*p.1)*exp2 (verticalPhase r a p-verticalPhase r b p):=by
  rw [shear_factor,shear_factor,sub_mul,map_sub_eq_div,div_eq_mul_inv,exp2_sub]
  ring

theorem vertical_ratio (r:ℕ)(a b p:GS (m:=m) (n:=n))(H:a.1=b.1):
    exp2 (verticalPhase r a p-verticalPhase r b p)=stdAddChar ((a.2-b.2)*p.2):=by
  unfold verticalPhase
  rw [H,show (((a.2.val:ℂ)+(b.1.val:ℂ)*(r:ℂ)/(m:ℂ))*(p.2.val:ℂ)/(n:ℂ)-
      ((b.2.val:ℂ)+(b.1.val:ℂ)*(r:ℂ)/(m:ℂ))*(p.2.val:ℂ)/(n:ℂ))=
      (a.2.val:ℂ)*(p.2.val:ℂ)/(n:ℂ)-(b.2.val:ℂ)*(p.2.val:ℂ)/(n:ℂ) by ring,
    exp2_sub,primitive_formula,primitive_formula,sub_mul,map_sub_eq_div]
#print axioms actual_shear_eigen
#print axioms shear_ratio
end AdS5CFT4.Localization.TwistedBethe
