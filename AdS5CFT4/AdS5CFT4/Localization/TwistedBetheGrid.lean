import AdS5CFT4.Localization.TwistedBetheTheta
/-! Finite orbifold shift, independent of the explicit theta
formula. The actual (m,n,r) Bethe root set on the torus is
periodic in both lattice directions: k wrap τ+r/m permutes
the complete row of j labels. Prove this via exact finite-cycle
products without ignoring a quasi-periodic boundary factor. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.TwistedBethe
def cycle (f:ℂ→ℂ)(n:ℕ)(d z:ℂ):ℂ:=∏j∈range n,f (z+(j:ℂ)*d)
theorem cycleStep (f:ℂ→ℂ)(n:ℕ)(d:ℂ)(H:∀z,f (z+(n:ℂ)*d)=f z)(z:ℂ):
    cycle f n d (z+d)=cycle f n d z:=by
  cases n with
  |zero=>simp [cycle]
  |succ n=>
    unfold cycle
    have E(j:ℕ):z+d+(j:ℂ)*d=z+((j+1:ℕ):ℂ)*d:=by push_cast;ring
    simp_rw [E]
    rw [prod_range_succ,prod_range_succ',H]
    simp only [Nat.cast_zero,zero_mul,add_zero]
theorem period_nat (f:ℂ→ℂ)(d:ℂ)(H:∀z,f (z+d)=f z)(k:ℕ)(z:ℂ):
    f (z+(k:ℂ)*d)=f z:=by
  induction k with
  |zero=>simp
  |succ k IH=>rw [show z+((k+1:ℕ):ℂ)*d=(z+(k:ℂ)*d)+d by push_cast;ring,H,IH]
theorem period_sub (f:ℂ→ℂ)(d:ℂ)(H:∀z,f (z+d)=f z)(z:ℂ):
    f (z-d)=f z:=by
  have E:=H (z-d)
  rw [sub_add_cancel] at E
  exact E.symm
def row(τ:ℂ)(δ:Fin 3→ℂ)(m:ℕ)(z:ℂ):ℂ:=cycle (kernel τ δ) m (1/(m:ℂ)) z
theorem rowStep (τ:ℂ)(δ:Fin 3→ℂ){m:ℕ}(M : 0 < m)(z:ℂ):
    row τ δ m (z+1/(m:ℂ))=row τ δ m z:=by
  unfold row
  apply cycleStep
  intro x
  rw [show (m:ℂ)*(1/(m:ℂ))=1 by field_simp [show (m:ℂ)≠0 by exact_mod_cast M.ne'],kernelOne]
theorem rowTau {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)(m:ℕ)(z:ℂ):
    row τ δ m (z+τ)=row τ δ m z:=by
  unfold row cycle
  apply prod_congr rfl;intro j _
  rw [show z+τ+(j:ℂ)*(1/(m:ℂ))=z+(j:ℂ)*(1/(m:ℂ))+τ by ring,kernelTau T δ B]
def stepY(τ:ℂ)(m n r:ℕ):ℂ:=(τ+(r:ℂ)/(m:ℂ))/(n:ℂ)
def grid(τ:ℂ)(δ:Fin 3→ℂ)(m n r:ℕ)(z:ℂ):ℂ:=cycle (row τ δ m) n (stepY τ m n r) z
theorem rowWrap {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1){m n:ℕ}(M : 0 < m)(N : 0 < n)(r:ℕ)(z:ℂ):
    row τ δ m (z+(n:ℂ)*stepY τ m n r)=row τ δ m z:=by
  have H:(n:ℂ)*stepY τ m n r=τ+(r:ℂ)*(1/(m:ℂ)):=by
    unfold stepY;field_simp [show (n:ℂ)≠0 by exact_mod_cast N.ne'] <;> ring
  rw [H,←add_assoc,period_nat _ _ (rowStep τ δ M),rowTau T δ B]
theorem gridStepX(τ:ℂ)(δ:Fin 3→ℂ){m:ℕ}(M : 0 < m)(n r:ℕ)(z:ℂ):
    grid τ δ m n r (z+1/(m:ℂ))=grid τ δ m n r z:=by
  unfold grid cycle;apply prod_congr rfl;intro j _
  rw [show z+1/(m:ℂ)+(j:ℂ)*stepY τ m n r=z+(j:ℂ)*stepY τ m n r+1/(m:ℂ) by ring,rowStep τ δ M]
theorem gridStepY {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1){m n:ℕ}(M : 0 < m)(N : 0 < n)(r:ℕ)(z:ℂ):
    grid τ δ m n r (z+stepY τ m n r)=grid τ δ m n r z:=by
  unfold grid
  exact cycleStep _ _ _ (rowWrap T δ B M N r) z
def point(τ:ℂ)(m n r:ℕ)(j:Fin m)(k:Fin n):ℂ:=(j:ℂ)*(1/(m:ℂ))+(k:ℂ)*stepY τ m n r
theorem gridShift {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1){m n:ℕ}(M : 0 < m)(N : 0 < n)(r:ℕ)(j:Fin m)(k:Fin n):
    grid τ δ m n r (-point τ m n r j k)=grid τ δ m n r 0:=by
  have X:=period_nat _ _ (gridStepX τ δ M n r) j.val
  have Y:=period_nat _ _ (gridStepY T δ B M N r) k.val
  rw [←Y (-point τ m n r j k),←X (-point τ m n r j k+(k:ℂ)*stepY τ m n r)]
  congr 1
  unfold point;ring
#print axioms gridShift
end AdS5CFT4.Localization.TwistedBethe
