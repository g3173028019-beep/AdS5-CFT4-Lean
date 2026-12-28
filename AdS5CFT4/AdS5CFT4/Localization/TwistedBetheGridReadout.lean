import AdS5CFT4.Localization.TwistedBetheGridFourier
/-! Bind the true Fourier color directions to the original r=0
standard elliptic Bethe root, including actual centered trace
constraint and a genuine local multiplier coordinate. Nonzero
characters give all tracefree tangent directions; eigenvalues are
not asserted nonzero. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.TwistedBethe
open DefectIndexTheta
variable {m n:ℕ}[NeZero m][NeZero n]
abbrev GGLabel:=GridGroup m n

theorem transport_regular {τ:ℂ}{δ:Fin 3→ℂ}(R:regular τ δ (centered τ m n 0)):
    regularAll τ δ (physicalGrid (m:=m) (n:=n) τ):=by
  intro p q a
  exact R ((labelEquiv m n).symm p) ((labelEquiv m n).symm q) a

theorem row_transport (τ:ℂ)(δ:Fin 3→ℂ)(p:GGLabel (m:=m) (n:=n)):
    allRow τ δ (physicalGrid τ) p=rowBA τ δ (centered τ m n 0) ((labelEquiv m n).symm p):=by
  unfold allRow rowBA physicalGrid
  apply Fintype.prod_equiv (labelEquiv m n).symm
  intro q;rfl

def gridMultiplier(τ:ℂ)(δ:Fin 3→ℂ)(m n:ℕ):ℂ:=Complex.log (grid τ δ m n 0 0)/(2*(Real.pi:ℂ)*I)

theorem actual_grid_multiplier {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)
    (R:regular τ δ (centered τ m n 0))(p:GGLabel (m:=m) (n:=n)):
    exp2 (gridMultiplier τ δ m n)=allRow τ δ (physicalGrid τ) p:=by
  have M:0 < m:=Nat.pos_of_ne_zero (NeZero.ne m)
  have N:0 < n:=Nat.pos_of_ne_zero (NeZero.ne n)
  have E:=regular_row R ((labelEquiv m n).symm p)
  rw [rows_common T δ B M N 0] at E
  unfold exp2 gridMultiplier
  have Z:2*(Real.pi:ℂ)*I≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  rw [show 2*(Real.pi:ℂ)*I*(Complex.log (grid τ δ m n 0 0)/(2*(Real.pi:ℂ)*I))=Complex.log (grid τ δ m n 0 0) by field_simp [Z],Complex.exp_log E,
    row_transport,rows_common T δ B M N 0]

theorem actual_root_fourier {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)
    (R:regular τ δ (centered τ m n 0))(a p:GGLabel (m:=m) (n:=n)) (A:a≠0):
    (∑q:GGLabel (m:=m) (n:=n),character a q)=0 ∧
    allBA τ δ (physicalGrid τ) (gridMultiplier τ δ m n) p=1 ∧
    HasDerivAt (fun t:ℂ↦allBA τ δ (tangent (physicalGrid τ) (character a) t)
      (gridMultiplier τ δ m n) p)
        (eigen (fun g↦L τ δ (groupPoint τ g)) a*character a p) 0:=by
  have R':regularAll τ δ (physicalGrid (m:=m) (n:=n) τ):=transport_regular R
  have E:=actual_grid_multiplier T δ B R p
  refine ⟨by rw [group_char_sum,if_neg A],?_,?_⟩
  · unfold allBA;rw [E,div_self (allrow_ne R' p)]
  · have H:=actual_BA_derivative T δ (physicalGrid τ) (character a) p (gridMultiplier τ δ m n) 0 R' E
    simpa only [zero_mul,mul_zero,add_zero,zero_add,physical_eigen T δ B] using H
#print axioms actual_root_fourier
end AdS5CFT4.Localization.TwistedBethe
