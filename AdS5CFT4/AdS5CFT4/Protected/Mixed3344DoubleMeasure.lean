import AdS5CFT4.Protected.Mixed3344BridgeEntries
import AdS5CFT4.Protected.CubicColorSixMeasure

/-! Actual seven-propagator selected 3344 graph (opposite cross edges
have multiplicity two; 12 has one; 34 has two). The original Gaussian
matrix fields carry four edge flavors. Each of three repeated pairs
contributes its exact S₂ pairing fiber, independent of coincident colors. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Finset MeasureTheory
open AdS5CFT4.Protected.FlavorWick (sew sew_factorial actual_sewing actual_L1 exponents exp_apply)
open scoped Classical ComplexConjugate
variable {N:ℕ}
abbrev SevenColor(N:ℕ):=Fin 7→I N
abbrev FourEntry(N:ℕ):=Fin 4×I N

def sevenFlavor:Fin 7→Fin 4:=![0,1,1,2,2,3,3]
def sevenIndexed(c:SevenColor N):Fin 7→FourEntry N:=fun i=>(sevenFlavor i,c i)

def mixedWeight(c d:SevenColor N):ℂ:=
 D (c 0) (c 4) (c 3)*quarticTensor (c 1) (c 2) (swap (d 3)) (swap (d 4))*
 (D (swap (d 0)) (c 6) (c 5)*quarticTensor (swap (d 1)) (swap (d 2)) (swap (d 5)) (swap (d 6)))

lemma q_swap12(i j k l:I N):quarticTensor i j k l=quarticTensor j i k l:=spoValue_swap12 _ _ _ _
lemma q_swap34(i j k l:I N):quarticTensor i j k l=quarticTensor i j l k:=spoValue_swap34 _ _ _ _

lemma both_perm{ι:Type*}(p:Equiv.Perm ι){a b:ι}(hne:a≠b)(Ha:p a=a∨p a=b)(Hb:p b=a∨p b=b):
 (p a=a∧p b=b)∨(p a=b∧p b=a):=by
 have H:p a≠p b:=p.injective.ne hne
 rcases Ha with h|h
 · left;exact ⟨h,Hb.resolve_left (fun q=>H (h.trans q.symm))⟩
 · right;exact ⟨h,Hb.resolve_right (fun q=>H (h.trans q.symm))⟩

lemma mixed_weight_invariance(c:SevenColor N)(p:Equiv.Perm (Fin 7))(hp:sevenFlavor∘p=sevenFlavor):
 mixedWeight c (c∘p)=mixedWeight c c:=by
 have H(i:Fin 7):sevenFlavor (p i)=sevenFlavor i:=congrFun hp i
 have F0:∀i:Fin 7,sevenFlavor i=sevenFlavor 0→i=0:=by decide
 have F1:∀i:Fin 7,sevenFlavor i=sevenFlavor 1→i=1∨i=2:=by decide
 have F2:∀i:Fin 7,sevenFlavor i=sevenFlavor 2→i=1∨i=2:=by decide
 have F3:∀i:Fin 7,sevenFlavor i=sevenFlavor 3→i=3∨i=4:=by decide
 have F4:∀i:Fin 7,sevenFlavor i=sevenFlavor 4→i=3∨i=4:=by decide
 have F5:∀i:Fin 7,sevenFlavor i=sevenFlavor 5→i=5∨i=6:=by decide
 have F6:∀i:Fin 7,sevenFlavor i=sevenFlavor 6→i=5∨i=6:=by decide
 have h0:=F0 _ (H 0)
 have h12:=both_perm p (show (1:Fin 7)≠2 by decide) (F1 _ (H 1)) (F2 _ (H 2))
 have h34:=both_perm p (show (3:Fin 7)≠4 by decide) (F3 _ (H 3)) (F4 _ (H 4))
 have h56:=both_perm p (show (5:Fin 7)≠6 by decide) (F5 _ (H 5)) (F6 _ (H 6))
 unfold mixedWeight;simp only [Function.comp_apply,h0]
 have A:quarticTensor (c 1) (c 2) (swap (c (p 3))) (swap (c (p 4)))=
   quarticTensor (c 1) (c 2) (swap (c 3)) (swap (c 4)):=by
  rcases h34 with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,q_swap34]
 have B:quarticTensor (swap (c (p 1))) (swap (c (p 2))) (swap (c (p 5))) (swap (c (p 6)))=
   quarticTensor (swap (c 1)) (swap (c 2)) (swap (c (p 5))) (swap (c (p 6))):=by
  rcases h12 with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,q_swap12]
 have C:quarticTensor (swap (c 1)) (swap (c 2)) (swap (c (p 5))) (swap (c (p 6)))=
   quarticTensor (swap (c 1)) (swap (c 2)) (swap (c 5)) (swap (c 6)):=by
  rcases h56 with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,q_swap34]
 rw [A,B,C]

lemma seven_flavor_count:sew sevenFlavor sevenFlavor=8:=by
 rw [sew_factorial]
 have E:∀i:Fin 4,exponents sevenFlavor i=if i=0 then 1 else 2:=by
  intro i
  simp only [exp_apply,AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits.bag,Multiset.coe_count]
  fin_cases i <;> norm_num [List.ofFn_succ,sevenFlavor,List.count_cons]
 unfold Gaussian.multiplicity
 simp only [E]
 norm_num [Fin.prod_univ_succ]

lemma seven_compatible(c d:SevenColor N)(p:Equiv.Perm (Fin 7)):
 sevenIndexed c∘p=sevenIndexed d↔(sevenFlavor∘p=sevenFlavor∧c∘p=d):=by
 constructor
 · intro h;constructor <;>funext i
   · exact congrArg Prod.fst (congrFun h i)
   · exact congrArg Prod.snd (congrFun h i)
 · rintro ⟨h1,h2⟩;funext i;apply Prod.ext
   · exact congrFun h1 i
   · exact congrFun h2 i

lemma seven_sum(c:SevenColor N):∑d:SevenColor N,mixedWeight c d*(sew (sevenIndexed c) (sevenIndexed d):ℂ)=8*mixedWeight c c:=by
 unfold sew
 simp_rw [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum]
 rw [sum_comm]
 have E(p:Equiv.Perm (Fin 7)):(∑d:SevenColor N,mixedWeight c d*(if sevenIndexed c∘p=sevenIndexed d then (1:ℂ) else 0))=
   if sevenFlavor∘p=sevenFlavor then mixedWeight c c else 0:=by
  by_cases h:sevenFlavor∘p=sevenFlavor
  · rw [if_pos h,sum_eq_single (c∘p)]
    · rw [if_pos ((seven_compatible c (c∘p) p).mpr ⟨h,rfl⟩),mul_one,mixed_weight_invariance c p h]
    · intro d hd hne;rw [if_neg (fun q=>hne ((seven_compatible c d p).mp q).2.symm),mul_zero]
    · simp
  · rw [if_neg h];apply sum_eq_zero;intro d hd
    rw [if_neg (fun q=>h ((seven_compatible c d p).mp q).1),mul_zero]
 simp_rw [E]
 have H(p:Equiv.Perm (Fin 7)):(if sevenFlavor∘p=sevenFlavor then mixedWeight c c else 0)=(if sevenFlavor∘p=sevenFlavor then (1:ℂ) else 0)*mixedWeight c c:=by split_ifs <;>simp
 simp_rw [H,←sum_mul]
 have S:(∑p:Equiv.Perm (Fin 7),if sevenFlavor∘p=sevenFlavor then (1:ℂ) else 0)=(sew sevenFlavor sevenFlavor:ℂ):=by unfold sew;push_cast;rfl
 rw [S,seven_flavor_count];norm_num

def sevenDensity(N:ℕ)(X:FourEntry N→ℂ):ℂ:=∑c:SevenColor N,∑d:SevenColor N,mixedWeight c d*(conj (∏i:Fin 7,X (sevenIndexed d i))*(∏i:Fin 7,X (sevenIndexed c i)))
def sevenMeasure(N:ℕ):ℂ:=∫X,sevenDensity N X ∂Gaussian.ensemble (FourEntry N)

lemma seven_L1(c d:SevenColor N):Integrable (fun X:FourEntry N→ℂ=>mixedWeight c d*(conj (∏i:Fin 7,X (sevenIndexed d i))*(∏i:Fin 7,X (sevenIndexed c i)))) (Gaussian.ensemble (FourEntry N)):=
 (actual_L1 (sevenIndexed c) (sevenIndexed d)).const_mul _

theorem actual_seven_measure(N:ℕ):sevenMeasure N=8*∑c:SevenColor N,mixedWeight c c:=by
 unfold sevenMeasure sevenDensity
 rw [integral_finsetSum _ (fun c _=>integrable_finsetSum _ (fun d _=>seven_L1 c d))]
 simp_rw [integral_finsetSum _ (fun d _=>seven_L1 _ d),integral_const_mul,actual_sewing,seven_sum,←mul_sum]

#print axioms mixed_weight_invariance
#print axioms seven_flavor_count
#print axioms actual_seven_measure
end AdS5CFT4.Protected.CubicColor
