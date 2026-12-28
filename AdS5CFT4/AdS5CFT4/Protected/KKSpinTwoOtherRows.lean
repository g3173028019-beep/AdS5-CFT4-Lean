import AdS5CFT4.Protected.KKSpinTwoMode
/-! Recovery: for the reciprocal transverse shear the remaining
base Einstein rows acquire only −(dH⊗dH)/2. Compute the extra
Ricci trace terms from the same literal fibre Christoffels, including
both logarithmic Hessians. The statement concerns absence of linear
constraints for this shear, not nonlinear consistency of an isolated
KK mode. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.Shear
open Finset
def extraBaseRicci (J:Jets)(ddf:F→I→I→ℝ)(i j:I):ℝ:=
 ∑a:F,(-ddf a i j+
  (∑k:I,christoffel J (.inr a) (.inr a) (.inl k)*
    christoffel J (.inl k) (.inl i) (.inl j))-
  (∑b:F,christoffel J (.inr a) (.inl i) (.inr b)*
    christoffel J (.inr b) (.inl j) (.inr a)))
lemma literal_base_rows(J:Jets)(ddf:F→I→I→ℝ)(i j:I):
 extraBaseRicci J ddf i j=
 ∑a:F,(-ddf a i j+(∑k:I,J.df a k*J.base k i j)-J.df a i*J.df a j):=by
 unfold extraBaseRicci
 apply sum_congr rfl;intro a _
 fin_cases a <;>simp [christoffel,Fin.sum_univ_two]
def secondJets (D DD:I→I→ℝ):F→I→I→ℝ:=![fun i j=>D i j+DD i j/2,fun i j=>D i j-DD i j/2]
theorem no_linear(G:I→I→ℝ)(Γ:I→I→I→ℝ)(f H:ℝ)(df dH dg dgradH:I→ℝ)
 (D DD:I→I→ℝ)(i j:I):
 extraBaseRicci (differenceJets G Γ f H df dH dg dgradH) (secondJets D DD) i j-
 extraBaseRicci (differenceJets G Γ f 0 df 0 dg 0) (secondJets D 0) i j=
 -dH i*dH j/2:=by
 rw [literal_base_rows,literal_base_rows]
 simp only [differenceJets,secondJets,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons,Pi.zero_apply,zero_div,add_zero,sub_zero]
 simp only [add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
 ring
end AdS5CFT4.Protected.KK.Shear
#print axioms AdS5CFT4.Protected.KK.Shear.no_linear
