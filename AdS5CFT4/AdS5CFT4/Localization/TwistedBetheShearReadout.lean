import AdS5CFT4.Localization.TwistedBetheShearFourier
/-! Original standard (m,n,r) root multiplier and genuine tracefree
Fourier tangent directions, for arbitrary finite integer r. The
physical standard-root regularity and flavor balance are explicit. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.TwistedBethe
open DefectIndexTheta
variable {m n:ℕ}[NeZero m][NeZero n]
abbrev GSR:=GridGroup m n

theorem transported_shear_regular {τ:ℂ}{δ:Fin 3→ℂ}{r:ℕ}(R:regular τ δ (centered τ m n r)):
    regularAll τ δ (shearedGrid (m:=m) (n:=n) τ r):=by
  intro p q a
  exact R ((labelEquiv m n).symm p) ((labelEquiv m n).symm q) a

theorem transported_shear_row (τ:ℂ)(δ:Fin 3→ℂ)(r:ℕ)(p:GSR (m:=m) (n:=n)):
    allRow τ δ (shearedGrid τ r) p=rowBA τ δ (centered τ m n r) ((labelEquiv m n).symm p):=by
  unfold allRow rowBA shearedGrid
  apply Fintype.prod_equiv (labelEquiv m n).symm
  intro q;rfl

def shearMultiplier (τ:ℂ)(δ:Fin 3→ℂ)(m n r:ℕ):ℂ:=Complex.log (grid τ δ m n r 0)/(2*(Real.pi:ℂ)*I)

theorem actual_shear_multiplier {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)(r:ℕ)
    (R:regular τ δ (centered τ m n r))(p:GSR (m:=m) (n:=n)):
    exp2 (shearMultiplier τ δ m n r)=allRow τ δ (shearedGrid τ r) p:=by
  have M:0 < m:=Nat.pos_of_ne_zero (NeZero.ne m)
  have N:0 < n:=Nat.pos_of_ne_zero (NeZero.ne n)
  have E:=regular_row R ((labelEquiv m n).symm p)
  rw [rows_common T δ B M N r] at E
  unfold exp2 shearMultiplier
  have Z:2*(Real.pi:ℂ)*I≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  rw [show 2*(Real.pi:ℂ)*I*(Complex.log (grid τ δ m n r 0)/(2*(Real.pi:ℂ)*I))=Complex.log (grid τ δ m n r 0) by field_simp [Z],Complex.exp_log E,
    transported_shear_row,rows_common T δ B M N r]

def shearEigen(τ:ℂ)(δ:Fin 3→ℂ)(r:ℕ)(a:GSR (m:=m) (n:=n)):ℂ:=
  ∑g,L τ δ (shearedPoint τ r g)*(1-shearCharacter r a g)

theorem actual_shear_root_fourier {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)(r:ℕ)
    (R:regular τ δ (centered τ m n r))(a p:GSR (m:=m) (n:=n)) (A:a≠0):
    (∑q:GSR (m:=m) (n:=n),shearCharacter r a q)=0 ∧
    allBA τ δ (shearedGrid τ r) (shearMultiplier τ δ m n r) p=1 ∧
    HasDerivAt (fun t:ℂ↦allBA τ δ (tangent (shearedGrid τ r) (shearCharacter r a) t)
      (shearMultiplier τ δ m n r) p)
        (shearEigen τ δ r a*shearCharacter r a p) 0:=by
  have R':regularAll τ δ (shearedGrid (m:=m) (n:=n) τ r):=transported_shear_regular R
  have E:=actual_shear_multiplier T δ B r R p
  refine ⟨by rw [shear_char_sum,if_neg A],?_,?_⟩
  · unfold allBA;rw [E,div_self (allrow_ne R' p)]
  · have H:=actual_BA_derivative T δ (shearedGrid τ r) (shearCharacter r a) p (shearMultiplier τ δ m n r) 0 R' E
    simpa only [zero_mul,mul_zero,add_zero,zero_add,actual_shear_eigen T δ B r,shearEigen] using H
#print axioms actual_shear_root_fourier
end AdS5CFT4.Localization.TwistedBethe
