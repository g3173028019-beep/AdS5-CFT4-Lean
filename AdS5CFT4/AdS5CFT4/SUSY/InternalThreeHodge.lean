import AdS5CFT4.SUSY.USp8SU4Content
/-! Actual flat Euclidean ambient six-space constant 3-forms.
Coefficients are in ordered triples. The oriented Hodge sign is
the parity of the shuffle of that subset followed by its complement.
The six-space is the ambient sphere-harmonic construction; this
is not a new spacetime assumption. -/
noncomputable section
namespace AdS5CFT4.SUSY.InternalThree
open Finset Set Set.powersetCard
abbrev Axis:=Fin 6
abbrev Triple:=powersetCard Axis 3
abbrev Form:=Triple→ℂ
def other(J:Triple):Triple:=⟨J.valᶜ,by
 change J.valᶜ.card=3
 rw [Finset.card_compl,Fintype.card_fin,J.property]⟩
lemma other_other(J:Triple):other (other J)=J:=by apply Subtype.ext;exact compl_compl _
lemma other_mem(J:Triple): (0:Axis)∈(other J).val ↔ (0:Axis)∉J.val:=Finset.mem_compl
def inversions(J:Triple):ℕ:=
 ((J.val.product (other J).val).filter (fun xy=>xy.2<xy.1)).card
def evenShuffle(J:Triple):Bool:=decide (inversions J % 2=0)
def orient(J:Triple):ℂ:=if evenShuffle J then 1 else -1
lemma inversion_complement(J:Triple):inversions J+inversions (other J)=9:=by
 let P:=J.val.product (other J).val
 let f:Axis×Axis→Prop:=fun xy=>xy.2<xy.1
 have E:((P.filter (fun xy=>¬ f xy)).map (Equiv.prodComm Axis Axis).toEmbedding)=
   ((other J).val.product J.val).filter f:=by
  apply Finset.ext;intro xy
  rcases xy with ⟨x,y⟩
  constructor
  · intro hxy
    obtain ⟨⟨a,b⟩,hmem,heq⟩:=Finset.mem_map.mp hxy
    have hf:=Finset.mem_filter.mp hmem
    have hm:=Finset.mem_product.mp hf.1
    change (b,a)=(x,y) at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl,rfl⟩:=heq
    have hn:a≠b:=by intro H;subst b;exact (Finset.mem_compl.mp hm.2) hm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.2,hm.1⟩,lt_of_le_of_ne (le_of_not_gt hf.2) hn⟩
  · intro hxy
    have hf:=Finset.mem_filter.mp hxy
    have hm:=Finset.mem_product.mp hf.1
    refine Finset.mem_map.mpr ⟨(y,x),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.2,hm.1⟩,not_lt_of_ge (le_of_lt hf.2)⟩,rfl⟩
 have H:=Finset.card_filter_add_card_filter_not (s:=P) f
 have C:=congrArg Finset.card E
 rw [Finset.card_map] at C
 change inversions J+inversions (other J)=_
 unfold inversions
 rw [other_other,←C]
 change (P.filter f).card+(P.filter (fun xy=>¬ f xy)).card=9
 rw [H]
 change (J.val ×ˢ (other J).val).card=9
 rw [Finset.card_product,J.property,(other J).property]
lemma parity_flip(J:Triple):evenShuffle (other J)= !(evenShuffle J):=by
 have H:=inversion_complement J
 unfold evenShuffle
 by_cases h:inversions J%2=0
 · have h':inversions (other J)%2≠0:=by omega
   simp [h,h']
 · have h':inversions (other J)%2=0:=by omega
   simp [h,h']
lemma orient_product(J:Triple):orient (other J)*orient J= -1:=by
 unfold orient
 rw [parity_flip]
 cases evenShuffle J <;>norm_num
lemma orient_sq(J:Triple):orient J*orient J=1:=by
 unfold orient
 split <;>norm_num
def star:Module.End ℂ Form where
 toFun x J:=orient (other J)*x (other J)
 map_add' x y:=by ext J;exact mul_add _ _ _
 map_smul' c x:=by ext J;change orient (other J)*(c*x (other J))=c*(orient (other J)*x (other J));ring
theorem actual_star_square(x:Form):star (star x)= -x:=by
 ext J
 change orient (other J)*(orient (other (other J))*x (other (other J)))= -x J
 rw [other_other,←mul_assoc,orient_product,neg_one_mul]
def eig(e:ℂ):Submodule ℂ Form:=LinearMap.ker (star-e • LinearMap.id)
lemma eig_iff(e:ℂ)(x:Form):x∈eig e ↔ ∀J:Triple,orient (other J)*x (other J)=e*x J:=by
 change ((star-e • (LinearMap.id : Module.End ℂ Form)) : Module.End ℂ Form) x=0 ↔ _
 rw [LinearMap.sub_apply,sub_eq_zero]
 constructor
 · intro h J;exact congrArg (fun y:Form=>y J) h
 · intro h;funext J;exact h J
abbrev Half:= {J:Triple// (0:Axis)∈J.val}
lemma half_card:Fintype.card Half=10:=by
 let F:=((Finset.univ:Finset Axis).powersetCard 3).filter (fun J=>({0}:Finset Axis)⊆J)
 let E : Half≃(↥F) := {
  toFun := fun J=>⟨J.val.val,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard_univ.mpr J.val.property,Finset.singleton_subset_iff.mpr J.property⟩⟩
  invFun := fun J=>⟨⟨J.val,Finset.mem_powersetCard_univ.mp (Finset.mem_filter.mp J.property).1⟩,Finset.singleton_subset_iff.mp (Finset.mem_filter.mp J.property).2⟩
  left_inv := by intro J;apply Subtype.ext;apply Subtype.ext;rfl
  right_inv := by intro J;apply Subtype.ext;rfl }
 rw [Fintype.card_congr E,Fintype.card_coe]
 unfold F
 rw [Finset.card_filter_powersetCard_subset _ _ _ (by simp) (by simp)]
 norm_num [Nat.choose]
def readHalf(e:ℂ):eig e→ₗ[ℂ] (Half→ℂ) where
 toFun x J:=x.val J.val
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def liftHalf(e:ℂ)(w:Half→ℂ)(J:Triple):ℂ:=
 if h:(0:Axis)∈J.val then w ⟨J,h⟩ else -e*orient (other J)*w ⟨other J,(other_mem J).mpr h⟩
lemma lift_at_half(e:ℂ)(w:Half→ℂ)(J:Triple)(h:(0:Axis)∈J.val):liftHalf e w J=w ⟨J,h⟩:=by simp [liftHalf,h]
lemma lift_at_other(e:ℂ)(w:Half→ℂ)(J:Triple)(h:(0:Axis)∉J.val):
 liftHalf e w J= -e*orient (other J)*w ⟨other J,(other_mem J).mpr h⟩:=by simp [liftHalf,h]
theorem actual_lift_eigen(e:ℂ)(he:e*e= -1)(w:Half→ℂ):liftHalf e w∈eig e:=by
 rw [eig_iff]
 intro J
 by_cases h:(0:Axis)∈J.val
 · have hn:(0:Axis)∉(other J).val:=fun E=>((other_mem J).mp E) h
   rw [lift_at_half _ _ J h,lift_at_other _ _ _ hn]
   have H:orient (other (other J))=orient J:=congrArg orient (other_other J)
   rw [H]
   have F:(⟨other (other J), (other_mem (other J)).mpr hn⟩:Half)=⟨J,h⟩:=Subtype.ext (other_other J)
   rw [F]
   calc _= -e*(orient (other J)*orient J)*w ⟨J,h⟩:=by ring
        _=_:=by rw [orient_product];ring
 · have hm: (0:Axis)∈(other J).val:=(other_mem J).mpr h
   rw [lift_at_half _ _ _ hm,lift_at_other _ _ J h]
   calc _= (-(e*e))*orient (other J)*w ⟨other J,hm⟩:=by rw [he];ring
        _=_:=by ring
theorem actual_read_inj(e:ℂ)(he:e*e= -1):Function.Injective (readHalf e):=by
 intro x y E
 apply Subtype.ext
 funext J
 by_cases h:(0:Axis)∈J.val
 · exact congrArg (fun w:Half→ℂ=>w ⟨J,h⟩) E
 · have E1:orient (other J)*x.val (other J)=e*x.val J:=(eig_iff e x.val).mp x.property J
   have E2:orient (other J)*y.val (other J)=e*y.val J:=(eig_iff e y.val).mp y.property J
   have R:x.val (other J)=y.val (other J):=congrArg (fun w:Half→ℂ=>w ⟨other J,(other_mem J).mpr h⟩) E
   rw [R,E2] at E1
   apply (mul_left_cancel₀ (b:=x.val J) (c:=y.val J) (a:=e) (by intro H;rw [H,zero_mul] at he;norm_num at he))
   exact E1.symm
theorem actual_read_surj(e:ℂ)(he:e*e= -1):Function.Surjective (readHalf e):=by
 intro w
 refine ⟨⟨liftHalf e w,actual_lift_eigen e he w⟩,?_⟩
 funext J
 exact lift_at_half _ _ J.val J.property
def actual_eig_equiv(e:ℂ)(he:e*e= -1):eig e≃ₗ[ℂ](Half→ℂ):=
 LinearEquiv.ofBijective (readHalf e) ⟨actual_read_inj e he,actual_read_surj e he⟩
theorem actual_ten(e:ℂ)(he:e*e= -1):Module.finrank ℂ (eig e)=10:=by
 rw [(actual_eig_equiv e he).finrank_eq]
 simp [half_card]
theorem selfdual_content:Module.finrank ℂ (eig Complex.I)=10 ∧
 Module.finrank ℂ (eig (-Complex.I))=10:=by
 constructor
 · exact actual_ten _ Complex.I_mul_I
 · apply actual_ten;rw [neg_mul_neg,Complex.I_mul_I]
#print axioms parity_flip
#print axioms actual_star_square
#print axioms actual_eig_equiv
#print axioms selfdual_content
end AdS5CFT4.SUSY.InternalThree
