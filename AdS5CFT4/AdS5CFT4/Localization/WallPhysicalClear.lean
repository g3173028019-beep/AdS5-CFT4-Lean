import AdS5CFT4.Localization.WallObservable
/-! The actual normalized Weyl physical Hilbert sesquilinear form
for every alternating Schwartz packet. The collision strata are
handled pointwise, not by an assumed measure-zero convention.
The genuine T[SU(N)] gauging preserves the entire mixed Gram
by the actual Cartan Plancherel theorem. -/
noncomputable section
open Complex Real MeasureTheory Matrix
open scoped FourierTransform SchwartzMap ComplexConjugate
namespace AdS5CFT4.Localization.WallObservable
open WallCartan WallHyper WallGlue

lemma alternating_collision{n:ℕ}(f:C n → ℂ)(F:Alt f)(x:C n)
    (X:¬Function.Injective (coord x)):f x=0:=by
  unfold Function.Injective at X
  push_neg at X
  obtain ⟨i,j,E,J⟩:=X
  have S:weyl (Equiv.swap i j) x=x:=by
    apply Subtype.ext
    ext k
    change coord x ((Equiv.swap i j) k)=coord x k
    by_cases K:k=i
    · subst k;simp [E]
    by_cases K':k=j
    · subst k;simp [E]
    · simp [Equiv.swap_apply_of_ne_of_ne K K']
  have H:=F (Equiv.swap i j) x
  rw [S] at H
  simp only [eps,Equiv.Perm.sign_swap J] at H
  norm_num at H
  linear_combination H/2

theorem class_clear{n:ℕ}(f:C n → ℂ)(F:Alt f)(x:C n):
    rad x*classFn f x=f x:=by
  by_cases X:Function.Injective (coord x)
  · have R:rad x≠0:=by unfold rad;exact_mod_cast Δ_nonzero X
    unfold classFn
    field_simp [R]
  · rw [alternating_collision f F x X]
    simp [classFn,alternating_collision f F x X]

theorem wall_clear{n:ℕ}(f:𝓢(C n,ℂ))(F:Alt f)(x:C n):
    rad x*S (classFn f) x=lift f x:=by
  by_cases X:Function.Injective (coord x)
  · rw [gluing f F x X,class_clear _ (alt_lift f F) x]
  · have R:rad x=0:=by unfold rad;exact_mod_cast Δ_zero X
    rw [R,zero_mul,alternating_collision _ (alt_lift f F) x X]

def measuredGram{n:ℕ}(f g:C n → ℂ):ℂ:=
    (∫x:C n,inner ℂ (rad x*f x) (rad x*g x))/(n.factorial:ℂ)

theorem source_gram{n:ℕ}(f g:𝓢(C n,ℂ))(F:Alt f)(G:Alt g):
    measuredGram (classFn f) (classFn g)=
      (∫x:C n,inner ℂ (f x) (g x))/(n.factorial:ℂ):=by
  unfold measuredGram
  simp_rw [class_clear _ F,class_clear _ G]

#print axioms class_clear
#print axioms wall_clear
#print axioms source_gram
end AdS5CFT4.Localization.WallObservable
