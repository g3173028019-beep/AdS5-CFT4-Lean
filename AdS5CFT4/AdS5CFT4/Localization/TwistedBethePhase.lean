import AdS5CFT4.Localization.TwistedBetheStandard
/-! Common multiplier of the actual SU(N) Bethe equations is
an Nth root of unity throughout the regular sector. Each
unordered color pair's contribution cancels exactly; there is
no extra assumed global phase or branch of log. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.TwistedBethe
open DefectIndexTheta
theorem kernelNeg(τ:ℂ)(δ:Fin 3→ℂ)(z:ℂ):kernel τ δ (-z)=(kernel τ δ z)⁻¹:=by
  unfold kernel
  simp_rw [pairNeg,←prod_inv_distrib]
theorem kernelZero {τ:ℂ}{δ:Fin 3→ℂ}(R:∀a,physical τ (δ a)≠0):kernel τ δ 0=1:=by
  unfold kernel pair
  simp_rw [neg_zero,expZero,add_zero,sub_zero,div_self (R _),mul_one,prod_const_one]
theorem product_cancel {ι:Type*}[DecidableEq ι](s:Finset ι)(K:ι→ι→ℂ)
    (D:∀i,K i i=1)(C:∀i j,K i j*K j i=1):
    (∏i∈s,∏j∈s,K i j)=1:=by
  induction s using Finset.induction_on with
  |empty=>simp
  |insert i s I IH=>
    rw [prod_insert I]
    simp only [prod_insert I,D,one_mul]
    rw [prod_mul_distrib,IH,mul_one,←prod_mul_distrib]
    exact prod_eq_one (fun j _↦C i j)
theorem kernel_nonzero {τ:ℂ}{δ:Fin 3→ℂ}{m n:ℕ}{u:Label m n→ℂ}(R:regular τ δ u)(p q:Label m n):
    kernel τ δ (u q-u p)≠0:=by
  unfold kernel pair
  apply prod_ne_zero_iff.mpr;intro a _
  exact mul_ne_zero (exp2_ne _) (div_ne_zero (R p q a).1 (R p q a).2)
theorem all_rows_product {τ:ℂ}{δ:Fin 3→ℂ}{m n:ℕ}{u:Label m n→ℂ}(R:regular τ δ u):
    (∏p,rowBA τ δ u p)=1:=by
  unfold rowBA
  apply product_cancel univ
  · intro p
    rw [sub_self,kernelZero]
    intro a;simpa using (R p p a).1
  · intro p q
    rw [show u p-u q=-(u q-u p) by ring,kernelNeg,mul_inv_cancel₀ (kernel_nonzero R p q)]
theorem actual_phase {τ:ℂ}(T:0<τ.im)(δ:Fin 3→ℂ)(B:∑a,δ a=1)
    {m n:ℕ}(M : 0 < m)(N : 0 < n)(r:ℕ)(R:regular τ δ (centered τ m n r)):
    grid τ δ m n r 0^(m*n)=1:=by
  have H:=all_rows_product R
  simp_rw [rows_common T δ B M N r,prod_const,card_univ,Fintype.card_prod,Fintype.card_fin] at H
  exact H
#print axioms actual_phase
end AdS5CFT4.Localization.TwistedBethe
