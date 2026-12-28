import AdS5CFT4.Protected.CubicColorSixMeasure

/-! The double-line graph uses four original Gaussian matrix colors
(two flavors appear twice), rather than six independent copies.
Every compatible pairing is counted, and the two independent S₂
fibers give four identical integrals because the cubic trace is symmetric.
No enumeration of all twelve-leg matchings is needed. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Finset MeasureTheory
open AdS5CFT4.Protected.FlavorWick (sew sew_factorial actual_sewing actual_L1 exponents exp_apply)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def flavor:Fin 6→Fin 4:=![0,1,2,2,3,3]
abbrev DoubleEntry(N:ℕ):=Fin 4×I N

def doubleIndexed(c:LineColor N):Fin 6→DoubleEntry N:=fun i=>(flavor i,c i)

lemma D_swap23(i j k:I N):D i j k=D i k j:=by
 rw [D_cyclic i j k,D_swap12 j k i,←D_cyclic i k j]

lemma same_double_weight(c:LineColor N)(p:Equiv.Perm (Fin 6))(hp:flavor∘p=flavor):doubleWeight c (c∘p)=doubleWeight c c:=by
 have H(i:Fin 6):flavor (p i)=flavor i:=congrFun hp i
 have F0:∀i:Fin 6,flavor i=flavor 0→i=0:=by decide
 have F1:∀i:Fin 6,flavor i=flavor 1→i=1:=by decide
 have F2:∀i:Fin 6,flavor i=flavor 2→i=2∨i=3:=by decide
 have F3:∀i:Fin 6,flavor i=flavor 3→i=2∨i=3:=by decide
 have F4:∀i:Fin 6,flavor i=flavor 4→i=4∨i=5:=by decide
 have F5:∀i:Fin 6,flavor i=flavor 5→i=4∨i=5:=by decide
 have h0:=F0 _ (H 0);have h1:=F1 _ (H 1)
 have E23:p 2≠p 3:=p.injective.ne (by decide)
 have E45:p 4≠p 5:=p.injective.ne (by decide)
 unfold doubleWeight; simp only [Function.comp_apply,h0,h1]
 rcases F2 _ (H 2) with h2|h2
 · have h3: p 3=3:=(F3 _ (H 3)).resolve_left (fun e=>E23 (h2.trans e.symm))
   rw [h2,h3]
   rcases F4 _ (H 4) with h4|h4
   · have h5:p 5=5:=(F5 _ (H 5)).resolve_left (fun e=>E45 (h4.trans e.symm))
     rw [h4,h5]
   · have h5:p 5=4:=(F5 _ (H 5)).resolve_right (fun e=>E45 (h4.trans e.symm))
     rw [h4,h5,D_swap23 (swap (c 0)) (swap (c 5)) (swap (c 4))]
 · have h3:p 3=2:=(F3 _ (H 3)).resolve_right (fun e=>E23 (h2.trans e.symm))
   rw [h2,h3,D_swap23 (swap (c 1)) (swap (c 3)) (swap (c 2))]
   rcases F4 _ (H 4) with h4|h4
   · have h5:p 5=5:=(F5 _ (H 5)).resolve_left (fun e=>E45 (h4.trans e.symm))
     rw [h4,h5]
   · have h5:p 5=4:=(F5 _ (H 5)).resolve_right (fun e=>E45 (h4.trans e.symm))
     rw [h4,h5,D_swap23 (swap (c 0)) (swap (c 5)) (swap (c 4))]

lemma flavor_count:sew flavor flavor=4:=by
 rw [sew_factorial]
 have E:∀i:Fin 4,exponents flavor i=if i<2 then 1 else 2:=by
  intro i
  simp only [exp_apply,AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits.bag,Multiset.coe_count]
  fin_cases i <;> norm_num [List.ofFn_succ,flavor,List.count_cons]
 unfold Gaussian.multiplicity
 simp only [E]
 norm_num [Fin.prod_univ_succ]

lemma repeated_compatible(c d:LineColor N)(p:Equiv.Perm (Fin 6)):
 doubleIndexed c∘p=doubleIndexed d↔(flavor∘p=flavor∧c∘p=d):=by
 constructor
 · intro h;constructor <;>funext i
   · exact congrArg Prod.fst (congrFun h i)
   · exact congrArg Prod.snd (congrFun h i)
 · rintro ⟨h1,h2⟩;funext i;apply Prod.ext
   · exact congrFun h1 i
   · exact congrFun h2 i

lemma sum_repeated_colors(c:LineColor N):∑d:LineColor N,doubleWeight c d*(sew (doubleIndexed c) (doubleIndexed d):ℂ)=4*doubleWeight c c:=by
 unfold sew
 simp_rw [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum]
 rw [sum_comm]
 have E(p:Equiv.Perm (Fin 6)):(∑d:LineColor N,doubleWeight c d*(if doubleIndexed c∘p=doubleIndexed d then (1:ℂ) else 0))=
   if flavor∘p=flavor then doubleWeight c c else 0:=by
  by_cases h:flavor∘p=flavor
  · rw [if_pos h,sum_eq_single (c∘p)]
    · rw [if_pos ((repeated_compatible c (c∘p) p).mpr ⟨h,rfl⟩),mul_one,same_double_weight c p h]
    · intro d hd hne;rw [if_neg (fun q=>hne ((repeated_compatible c d p).mp q).2.symm),mul_zero]
    · simp
  · rw [if_neg h];apply sum_eq_zero;intro d hd
    rw [if_neg (fun q=>h ((repeated_compatible c d p).mp q).1),mul_zero]
 simp_rw [E]
 have H(p:Equiv.Perm (Fin 6)):(if flavor∘p=flavor then doubleWeight c c else 0)=(if flavor∘p=flavor then (1:ℂ) else 0)*doubleWeight c c:=by split_ifs <;>simp
 simp_rw [H,←sum_mul]
 have S:(∑p:Equiv.Perm (Fin 6),if flavor∘p=flavor then (1:ℂ) else 0)=(sew flavor flavor:ℂ):=by
  unfold sew;push_cast;rfl
 rw [S,flavor_count];norm_num

def repeatedDensity(N:ℕ)(X:DoubleEntry N→ℂ):ℂ:=
 ∑c:LineColor N,∑d:LineColor N,doubleWeight c d*(conj (∏i:Fin 6,X (doubleIndexed d i))*(∏i:Fin 6,X (doubleIndexed c i)))
def repeatedMeasure(N:ℕ):ℂ:=∫X,repeatedDensity N X ∂Gaussian.ensemble (DoubleEntry N)

lemma repeated_L1(c d:LineColor N):Integrable (fun X:DoubleEntry N→ℂ=>doubleWeight c d*(conj (∏i:Fin 6,X (doubleIndexed d i))*(∏i:Fin 6,X (doubleIndexed c i)))) (Gaussian.ensemble (DoubleEntry N)):=
 (actual_L1 (doubleIndexed c) (doubleIndexed d)).const_mul _

theorem actual_repeated_measure(N:ℕ):repeatedMeasure N=4*doubleNetwork N:=by
 unfold repeatedMeasure repeatedDensity
 rw [integral_finsetSum _ (fun c _=>integrable_finsetSum _ (fun d _=>repeated_L1 c d))]
 simp_rw [integral_finsetSum _ (fun d _=>repeated_L1 _ d),integral_const_mul,actual_sewing,sum_repeated_colors,←mul_sum]
 rw [←actual_six_measure,actual_double_measure]

#print axioms flavor_count
#print axioms sum_repeated_colors
#print axioms actual_repeated_measure
end AdS5CFT4.Protected.CubicColor
