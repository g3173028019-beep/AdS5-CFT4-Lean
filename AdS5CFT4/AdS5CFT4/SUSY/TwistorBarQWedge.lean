import AdS5CFT4.Perturbative.TwistorFiveCofactor
/-! Genuine exterior degree-four numerator, its first
multilinear variation, and the unique nonzero replacement
under an extra identical odd row. No commuting-Grassmann
calculation is used. -/
noncomputable section
namespace AdS5CFT4.SUSY.TwistorBarQ
open Finset
variable {V:Type*}[AddCommGroup V][Module ℂ V]
def odd(v:V):ExteriorAlgebra ℂ V:=ExteriorAlgebra.ι ℂ v
def wed(q:Fin 4→V):ExteriorAlgebra ℂ V:=ExteriorAlgebra.ιMulti ℂ 4 q
def pref(v:V)(q:Fin 4→V):Fin 5→V:=Fin.cases v q
def wr(q s:Fin 4→V)(a:Fin 4):ExteriorAlgebra ℂ V:=wed (Function.update q a (s a))
def mix(q s:Fin 4→V):ExteriorAlgebra ℂ V:=∑a:Fin 4,wr q s a
lemma prefix_wedge(v:V)(q:Fin 4→V):
 ExteriorAlgebra.ιMulti ℂ 5 (pref v q)=odd v*wed q:=by
 rw [ExteriorAlgebra.ιMulti_succ_apply]
 rfl
lemma duplicate_prefix(q:Fin 4→V)(b:Fin 4):odd (q b)*wed q=0:=by
 rw [←prefix_wedge]
 apply (ExteriorAlgebra.ιMulti ℂ 5).map_eq_zero_of_eq (pref (q b) q) (i:=0) (j:=b.succ)
 · rfl
 · exact (Fin.succ_ne_zero b).symm
lemma replacement_other(q s:Fin 4→V)(a b:Fin 4)(h:a≠b):
 odd (q b)*wr q s a=0:=by
 rw [wr,←prefix_wedge]
 apply (ExteriorAlgebra.ιMulti ℂ 5).map_eq_zero_of_eq (pref (q b) (Function.update q a (s a))) (i:=0) (j:=b.succ)
 · change q b=Function.update q a (s a) b
   rw [Function.update_of_ne h.symm]
 · exact (Fin.succ_ne_zero b).symm
lemma replacement_same(q s:Fin 4→V)(b:Fin 4):
 odd (q b)*wr q s b= -(odd (s b)*wed q):=by
 have H:pref (s b) q=(pref (q b) (Function.update q b (s b))) ∘ Equiv.swap 0 b.succ:=by
  funext i
  refine Fin.cases ?_ (fun a=>?_) i
  · simp [pref]
  · by_cases h:a=b
    · subst a;simp [pref]
    · have N:a.succ≠b.succ:=fun E=>h (Fin.succ_inj.mp E)
      simp [pref,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a) N,Function.update_of_ne h]
 have K:ExteriorAlgebra.ιMulti ℂ 5 (pref (s b) q)=
     -ExteriorAlgebra.ιMulti ℂ 5 (pref (q b) (Function.update q b (s b))):=by
  rw [H,(ExteriorAlgebra.ιMulti ℂ 5).map_swap (v:=pref (q b) (Function.update q b (s b))) (Fin.succ_ne_zero b).symm]
 rw [prefix_wedge,prefix_wedge,←wr] at K
 rw [K,neg_neg]
theorem actual_mixed_row(q s:Fin 4→V)(b:Fin 4):odd (q b)*mix q s= -(odd (s b)*wed q):=by
 rw [mix,mul_sum,sum_eq_single b]
 · exact replacement_same q s b
 · intro a ha h;exact replacement_other q s a b h
 · simp
lemma actual_wedge_lin(q s:Fin 4→V)(u c:ℂ):
 (∑a:Fin 4,wed (Function.update q a (u • q a-c • s a)))=
 (4*u) • wed q-c • mix q s:=by
 unfold wed mix wr
 simp only [AlternatingMap.map_update_sub,AlternatingMap.map_update_smul,Function.update_eq_self,
   sum_sub_distrib]
 rw [←sum_smul,←smul_sum]
 simp [nsmul_eq_mul,wed]
#print axioms prefix_wedge
#print axioms actual_mixed_row
#print axioms actual_wedge_lin
end AdS5CFT4.SUSY.TwistorBarQ
