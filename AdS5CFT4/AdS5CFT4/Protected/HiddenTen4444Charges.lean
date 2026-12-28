import AdS5CFT4.Protected.HiddenTenMellinCharge
/-! The actual degree-two equal-charge Taylor projection of the
ten-dimensional generating density. All six edge powers solve
the literal four homogeneity constraints. The six surviving
pair configurations follow by arithmetic, not a fitted
Mellin numerator or assumed R-polynomial. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Complex MvPolynomial Finset

abbrev Triple:=Fin 3×Fin 3×Fin 3
def pairConfig(t:Triple):Config 2:=![t.1,t.1,t.2.1,t.2.1,t.2.2,t.2.2]
def compositions:Finset Triple:={(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)}
def q4444:Expo:=Finsupp.single 0 2+Finsupp.single 1 2+Finsupp.single 2 2+Finsupp.single 3 2

lemma pair_inj:Function.Injective pairConfig:=by
 intro t u h
 exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 2) (congrFun h 4))

lemma composition_degree(t:Triple):t∈compositions↔t.1.val+t.2.1.val+t.2.2.val=2:=by
 rcases t with ⟨i,j,k⟩
 fin_cases i <;>fin_cases j <;>fin_cases k <;>decide

lemma degree_pair(t:Triple)(h:t∈compositions):fullDegree (pairConfig t)=q4444:=by
 have E: t.1.val+t.2.1.val+t.2.2.val=2:=(composition_degree t).mp h
 ext i
 obtain ⟨A,B,C,D⟩:=four_rows (pairConfig t)
 fin_cases i <;>simp [q4444,pairConfig,Finsupp.single_apply] at A B C D ⊢ <;>omega

theorem classify_4444(f:Config 2)(h:fullDegree f=q4444):
 ∃t∈compositions, f=pairConfig t:=by
 obtain ⟨A,B,C,D⟩:=four_rows f
 rw [h] at A B C D
 simp [q4444,Finsupp.single_apply] at A B C D
 let t:Triple:=(f 0,f 2,f 4)
 refine ⟨t,(composition_degree t).mpr (by change (f 0).val+(f 2).val+(f 4).val=2;omega),?_⟩
 funext i;apply Fin.ext
 fin_cases i <;>simp [pairConfig,t] <;>omega

theorem actual_4444_charge(g c:Edge→ℂ):
 (fullJet 2 g c).coeff q4444=∑t∈compositions,∏e:Edge,edgeCoeff (g e) (c e) (pairConfig t e).val:=by
 rw [actual_charge_coeff]
 have M:(univ.filter (fun f:Config 2=>q4444=fullDegree f))=compositions.image pairConfig:=by
   ext f
   simp only [mem_filter,mem_univ,true_and,mem_image]
   constructor
   · intro h
     obtain ⟨t,ht,H⟩:=classify_4444 f h.symm
     exact ⟨t,ht,H.symm⟩
   · rintro ⟨t,ht,rfl⟩
     exact (degree_pair t ht).symm
 rw [←sum_filter,M,sum_image (fun a _ b _ h=>pair_inj h)]

#print axioms classify_4444
#print axioms actual_4444_charge
end AdS5CFT4.Protected.HiddenTen
