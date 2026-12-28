import AdS5CFT4.Localization.TwistedBetheGrid
/-! All standard finite-color (m,n,r) solutions of the original
elliptic Bethe equations, in the physical regular chamber.
The actual SU(mn) trace constraint is enforced by centering,
not by deleting a color. All roots interact with the true
three-flavor theta kernel. No assertion that these standard
roots exhaust nonstandard or continuous families. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.TwistedBethe
abbrev Label(m n:ℕ):=Fin m×Fin n
def rawPoint(τ:ℂ)(m n r:ℕ)(p:Label m n):ℂ:=point τ m n r p.1 p.2
def centered(τ:ℂ)(m n r:ℕ)(p:Label m n):ℂ:=
  rawPoint τ m n r p-(∑q:Label m n,rawPoint τ m n r q)/((m*n:ℕ):ℂ)
theorem sum_centered(τ:ℂ){m n:ℕ}(M : 0 < m)(N : 0 < n)(r:ℕ):
    (∑p:Label m n,centered τ m n r p)=0:=by
  unfold centered
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]
  field_simp [show ((m*n:ℕ):ℂ)≠0 by exact_mod_cast (Nat.mul_pos M N).ne'] <;> ring
def rowBA(τ:ℂ)(δ:Fin 3→ℂ){m n:ℕ}(u:Label m n→ℂ)(p:Label m n):ℂ:=
  ∏q,kernel τ δ (u q-u p)
def BA(τ:ℂ)(δ:Fin 3→ℂ){m n:ℕ}(u:Label m n→ℂ)(phase:ℂ)(p:Label m n):ℂ:=
  phase/rowBA τ δ u p
theorem centered_diff(τ:ℂ)(m n r:ℕ)(p q:Label m n):
    centered τ m n r q-centered τ m n r p=rawPoint τ m n r q-rawPoint τ m n r p:=by
  unfold centered;ring
theorem rowBA_grid(τ:ℂ)(δ:Fin 3→ℂ)(m n r:ℕ)(p:Label m n):
    rowBA τ δ (centered τ m n r) p=grid τ δ m n r (-rawPoint τ m n r p):=by
  unfold rowBA grid cycle row
  simp_rw [centered_diff]
  rw [Fintype.prod_prod_type_right]
  change (∏ k : Fin n, ∏ j : Fin m, kernel τ δ
    ((j.val:ℂ)*(1/(m:ℂ))+(k.val:ℂ)*stepY τ m n r-rawPoint τ m n r p))=_
  calc
    _=∏k∈range n,∏j:Fin m,kernel τ δ ((j.val:ℂ)*(1/(m:ℂ))+(k:ℂ)*stepY τ m n r-rawPoint τ m n r p):=
      Fin.prod_univ_eq_prod_range (fun k:ℕ↦∏j:Fin m,kernel τ δ ((j.val:ℂ)*(1/(m:ℂ))+(k:ℂ)*stepY τ m n r-rawPoint τ m n r p)) n
    _=∏k∈range n,∏j∈range m,kernel τ δ ((j:ℂ)*(1/(m:ℂ))+(k:ℂ)*stepY τ m n r-rawPoint τ m n r p):=by
      apply prod_congr rfl;intro k _
      exact Fin.prod_univ_eq_prod_range (fun j:ℕ↦kernel τ δ ((j:ℂ)*(1/(m:ℂ))+(k:ℂ)*stepY τ m n r-rawPoint τ m n r p)) m
    _=_:=by
      apply prod_congr rfl;intro k K
      apply prod_congr rfl;intro j J
      congr 1
      ring
theorem rows_common {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)
    {m n:ℕ}(M : 0 < m)(N : 0 < n)(r:ℕ)(p:Label m n):
    rowBA τ δ (centered τ m n r) p=grid τ δ m n r 0:=by
  rw [rowBA_grid]
  exact gridShift T δ B M N r p.1 p.2
def regular(τ:ℂ)(δ:Fin 3→ℂ){m n:ℕ}(u:Label m n→ℂ):Prop:=
  ∀p q a,DefectIndexTheta.physical τ (δ a+(u q-u p))≠0 ∧
    DefectIndexTheta.physical τ (δ a-(u q-u p))≠0
theorem regular_row {τ:ℂ}{δ:Fin 3→ℂ}{m n:ℕ}{u:Label m n→ℂ}(R:regular τ δ u)(p:Label m n):
    rowBA τ δ u p≠0:=by
  unfold rowBA kernel pair
  apply prod_ne_zero_iff.mpr;intro q _
  apply prod_ne_zero_iff.mpr;intro a _
  exact mul_ne_zero (DefectIndexTheta.exp2_ne _) (div_ne_zero (R p q a).1 (R p q a).2)
theorem actual_bethe {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)
    {m n:ℕ}(M : 0 < m)(N : 0 < n)(r:ℕ)(R:regular τ δ (centered τ m n r)):
    (∑p:Label m n,centered τ m n r p)=0 ∧
    ∀p,BA τ δ (centered τ m n r) (grid τ δ m n r 0) p=1:=by
  refine ⟨sum_centered τ M N r,fun p↦?_⟩
  unfold BA
  rw [←rows_common T δ B M N r p]
  exact div_self (regular_row R p)
#print axioms actual_bethe
end AdS5CFT4.Localization.TwistedBethe
