import AdS5CFT4.Protected.HiddenTen4444Density
/-! Actual unequal (3,3,4,4) degree projection of the original
hidden-ten-dimensional Gamma-generating density. The heavier
pair forces one extra (34) Taylor power; the remaining powers
are exactly one among the three opposite-edge pairings. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Complex MvPolynomial Finset

abbrev Triple34:=Fin 2×Fin 2×Fin 2
def cfg34(t:Triple34):Config 2:=![⟨t.1.val,by omega⟩,⟨t.1.val+1,by omega⟩,
 ⟨t.2.1.val,by omega⟩,⟨t.2.1.val,by omega⟩,⟨t.2.2.val,by omega⟩,⟨t.2.2.val,by omega⟩]
def comp34:Finset Triple34:={(1,0,0),(0,1,0),(0,0,1)}
def q3344:Expo:=Finsupp.single 0 1+Finsupp.single 1 1+Finsupp.single 2 2+Finsupp.single 3 2

lemma cfg34_inj:Function.Injective cfg34:=by
 intro p q h
 have A:=congrArg Fin.val (congrFun h 0)
 have B:=congrArg Fin.val (congrFun h 2)
 have C:=congrArg Fin.val (congrFun h 4)
 exact Prod.ext (Fin.ext A) (Prod.ext (Fin.ext B) (Fin.ext C))

lemma degree34_eq(t:Triple34):t∈comp34↔t.1.val+t.2.1.val+t.2.2.val=1:=by
 rcases t with ⟨i,j,k⟩
 fin_cases i <;>fin_cases j <;>fin_cases k <;>decide

lemma degree34(t:Triple34)(h:t∈comp34):fullDegree (cfg34 t)=q3344:=by
 have E: t.1.val+t.2.1.val+t.2.2.val=1:=(degree34_eq t).mp h
 ext i
 obtain ⟨A,B,C,D⟩:=four_rows (cfg34 t)
 fin_cases i <;>simp [q3344,cfg34,Finsupp.single_apply] at A B C D ⊢ <;>omega

theorem classify_3344(f:Config 2)(h:fullDegree f=q3344):
 ∃t∈comp34,f=cfg34 t:=by
 obtain ⟨A,B,C,D⟩:=four_rows f
 rw [h] at A B C D
 simp [q3344,Finsupp.single_apply] at A B C D
 let t:Triple34:=(⟨(f 0).val,by omega⟩,⟨(f 2).val,by omega⟩,⟨(f 4).val,by omega⟩)
 refine ⟨t,(degree34_eq t).mpr (by change (f 0).val+(f 2).val+(f 4).val=1;omega),?_⟩
 funext i;apply Fin.ext
 fin_cases i <;>simp [cfg34,t] <;>omega

theorem actual_3344_charge(g c:Edge→ℂ):
 (fullJet 2 g c).coeff q3344=∑t∈comp34,∏e:Edge,edgeCoeff (g e) (c e) (cfg34 t e).val:=by
 rw [actual_charge_coeff]
 have M:(univ.filter (fun f:Config 2=>q3344=fullDegree f))=comp34.image cfg34:=by
   ext f
   simp only [mem_filter,mem_univ,true_and,mem_image]
   constructor
   · intro h
     obtain ⟨t,ht,H⟩:=classify_3344 f h.symm
     exact ⟨t,ht,H.symm⟩
   · rintro ⟨t,ht,rfl⟩
     exact (degree34 t ht).symm
 rw [←sum_filter,M,sum_image (fun a _ b _ h=>cfg34_inj h)]

#print axioms classify_3344
#print axioms actual_3344_charge
end AdS5CFT4.Protected.HiddenTen
