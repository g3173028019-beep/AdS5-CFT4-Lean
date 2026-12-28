import AdS5CFT4.SUSY.MixedWardRootDictionary

/-! Inhomogeneous Ward reconstruction, not assuming a free-field
particular solution. Two supplied one-variable twisted
polynomials at the regular distinct twist roots r,s determine
all four boundary lines by exchange symmetry. Compatibility
at the crossing is necessary and sufficient; an explicit
symmetric polynomial interpolation gives a particular solution,
and the already verified Ward-product kernel gives every other
solution. The quantum values of the twisted polynomials remain
separate physical inputs. -/
noncomputable section
open Polynomial
open scoped Polynomial.Bivariate
namespace AdS5CFT4.SUSY.MixedWard
variable {K:Type*}[Field K]
def cardinal(r s:K):K[X]:=C (r-s)⁻¹*(X-C s)
lemma cardinal_self {r s:K}(ne:r≠s):(cardinal r s).eval r=1:=by
 simp [cardinal,inv_mul_cancel₀ (sub_ne_zero.mpr ne)]
lemma cardinal_other(r s:K):(cardinal r s).eval s=0:=by simp [cardinal]
lemma cardinal_degree(r s:K):(cardinal r s).natDegree≤1:=by
 unfold cardinal
 exact natDegree_mul_le.trans (by simp)

def interpolation(r s:K)(g h:K[X]):K[X][Y]:=
 C (cardinal r s)*g.map C+C (cardinal s r)*h.map C+
 C g*(cardinal r s).map C+C h*(cardinal s r).map C-
 (CC (g.eval r)*C (cardinal r s)*(cardinal r s).map C+
  CC (g.eval s)*C (cardinal r s)*(cardinal s r).map C+
  CC (h.eval r)*C (cardinal s r)*(cardinal r s).map C+
  CC (h.eval s)*C (cardinal s r)*(cardinal s r).map C)

def Boundary(P:K[X][Y])(r s:K)(g h:K[X]):Prop:=
 ∀x:K,P.evalEval r x=g.eval x∧P.evalEval s x=h.eval x∧
   P.evalEval x r=g.eval x∧P.evalEval x s=h.eval x

theorem compatible {P:K[X][Y]}{r s:K}{g h:K[X]}(B:Boundary P r s g h):
 g.eval s=h.eval r:=(B s).1.symm.trans (B r).2.2.2

theorem interpolation_boundary {r s:K}(ne:r≠s)(g h:K[X])(compat:g.eval s=h.eval r):
 Boundary (interpolation r s g h) r s g h:=by
 intro x
 have R:=cardinal_self ne
 have S:=cardinal_self ne.symm
 unfold interpolation
 simp only [evalEval_add,evalEval_sub,evalEval_mul,evalEval_C,evalEval_map_C,evalEval_CC,eval_C,R,S,
   cardinal_other,one_mul,mul_one,mul_zero,zero_mul,zero_add,add_zero]
 rw [compat]
 refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem interpolation_symmetric {r s:K}(g h:K[X])(compat:g.eval s=h.eval r):
 Bivariate.swap (interpolation r s g h)=interpolation r s g h:=by
 unfold interpolation
 simp only [map_add,map_sub,map_mul,Bivariate.swap_C,Bivariate.swap_map_C,Bivariate.swap_C_C,Polynomial.map_C]
 rw [compat]
 ring

/-- The particular solution is in the required bidegree whenever
the supplied protected twists are; the corner subtraction has
degree one in each root. -/
theorem interpolation_degree {r s:K}(g h:K[X])(compat:g.eval s=h.eval r)
 {n:ℕ}(hn:1≤n)(hg:g.natDegree≤n)(hh:h.natDegree≤n):
 bidegLE (interpolation r s g h) n:=by
 unfold bidegLE
 rw [interpolation_symmetric g h compat]
 suffices E:(interpolation r s g h).natDegree≤n from ⟨E,E⟩
 unfold interpolation
 have liftDeg (p:K[X]):(p.map (C:K→+*K[X])).natDegree=p.natDegree:=
  natDegree_map_eq_of_injective C_injective p
 have term (f p:K[X])(hp:p.natDegree≤n):(C f*p.map C).natDegree≤n:=by
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add,liftDeg];exact hp)
 have term2 (u:K)(f p:K[X])(hp:p.natDegree≤n):(CC u*C f*p.map C).natDegree≤n:=by
  rw [←C_mul]
  exact term _ _ hp
 apply (natDegree_sub_le _ _).trans
 apply max_le_iff.mpr
 refine ⟨?_,?_⟩
 · apply (natDegree_add_le _ _).trans
   apply max_le_iff.mpr
   refine ⟨?_,term _ _ ((cardinal_degree s r).trans hn)⟩
   apply (natDegree_add_le _ _).trans
   apply max_le_iff.mpr
   refine ⟨?_,term _ _ ((cardinal_degree r s).trans hn)⟩
   apply (natDegree_add_le _ _).trans
   exact max_le_iff.mpr ⟨term _ _ hg,term _ _ hh⟩
 · apply (natDegree_add_le _ _).trans
   apply max_le_iff.mpr
   refine ⟨?_,term2 _ _ _ ((cardinal_degree s r).trans hn)⟩
   apply (natDegree_add_le _ _).trans
   apply max_le_iff.mpr
   refine ⟨?_,term2 _ _ _ ((cardinal_degree r s).trans hn)⟩
   apply (natDegree_add_le _ _).trans
   exact max_le_iff.mpr ⟨term2 _ _ _ ((cardinal_degree r s).trans hn),
    term2 _ _ _ ((cardinal_degree s r).trans hn)⟩

theorem inhomogeneous_ward [Infinite K]{P:K[X][Y]}{r s:K}(ne:r≠s)(g h:K[X])
 (compat:g.eval s=h.eval r):
 Boundary P r s g h↔∃! Q:K[X][Y],P=interpolation r s g h+wardProduct r s*Q:=by
 constructor
 · intro B
   have C:=interpolation_boundary ne g h compat
   have H:∀x:K,(P-interpolation r s g h).evalEval x r=0∧
     (P-interpolation r s g h).evalEval x s=0∧
     (P-interpolation r s g h).evalEval r x=0∧
     (P-interpolation r s g h).evalEval s x=0:=by
    intro x
    simp only [evalEval_sub,(B x).1,(B x).2.1,(B x).2.2.1,(B x).2.2.2,
      (C x).1,(C x).2.1,(C x).2.2.1,(C x).2.2.2,sub_self,true_and]
   obtain ⟨Q,E,U⟩:=four_factor ne (pointwise_four _ _ _ H)
   refine ⟨Q,by rw [sub_eq_iff_eq_add.mp E,add_comm],?_⟩
   intro Q' E'
   apply U
   rw [E'];abel
 · rintro ⟨Q,E,_⟩
   have C:=interpolation_boundary ne g h compat
   intro x
   rw [E]
   simp only [evalEval_add,evalEval_mul,root_product_eval,sub_self,zero_mul,mul_zero,add_zero,
    (C x).1,(C x).2.1,(C x).2.2.1,(C x).2.2.2,true_and]
#print axioms interpolation_boundary
#print axioms interpolation_symmetric
#print axioms interpolation_degree
#print axioms inhomogeneous_ward
end AdS5CFT4.SUSY.MixedWard
