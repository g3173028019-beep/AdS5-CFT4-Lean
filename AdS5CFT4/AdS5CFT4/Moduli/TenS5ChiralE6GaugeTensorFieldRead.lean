import AdS5CFT4.Moduli.TenS5ChiralE6GaugeTensorMass
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open scoped BigOperators
section Fields
variable {F2:Type*}[AddCommGroup F2][Module ℝ F2]
def lowerFields(d:Vec)(χ:ℝ)(F:Idx→F2)(n:Idx):F2:=∑m:Idx,lower d χ n m•F m
lemma actual_row_two(d:Vec)(χ:ℝ)(F:Idx→F2)(n a b:Idx)(h:a≠b)(A B:ℝ)(ra:lower d χ n a=A)(rb:lower d χ n b=B)(r0:∀m,m≠a→m≠b→lower d χ n m=0):lowerFields d χ F n=A•F a+B•F b:=by
 have E(m:Idx):lower d χ n m•F m=(if m=a then A•F m else 0)+(if m=b then B•F m else 0):=by
   by_cases ha:m=a
   · subst m;simp [ra,h]
   · by_cases hb:m=b
     · subst m;simp [rb,ha]
     · simp [ha,hb,r0 m ha hb]
 unfold lowerFields;simp_rw [E,sum_add_distrib];simp
lemma actual_row_one(d:Vec)(χ:ℝ)(F:Idx→F2)(n:Idx)(A:ℝ)(ra:lower d χ n n=A)(r0:∀m,m≠n→lower d χ n m=0):lowerFields d χ F n=A•F n:=by
 unfold lowerFields;rw [sum_eq_single n,ra]
 · intro m _ hm;rw [r0 m hm,zero_smul]
 · simp
/-- Exact three independent original 27 rows, off diagonal fixed
by actual symmetric lower coset and signed chiral support. -/
theorem actual_MF_block(d:Vec)(tp:∀i,0<d i)(χ:ℝ)(i:Axis)(F:Idx→F2):
 lowerFields d χ F (gaugeOf i)=fG d χ i•F (gaugeOf i)+cGU d χ i•F (activeT i)∧
 lowerFields d χ F (activeT i)=cGU d χ i•F (gaugeOf i)+fU d χ i•F (activeT i)∧
 lowerFields d χ F (passiveT i)=fV d i•F (passiveT i):=by
 obtain ⟨G,A,P,hg,ha,hp,hs,hga,hap,hgp⟩:=cert_tensor_triplet i
 obtain ⟨FG,FU,FV,C⟩:=actual_gaugeTensor_entries d tp χ i
 have C':lower d χ (activeT i) (gaugeOf i)=cGU d χ i:=by
   have H:=congrArg (fun M:M27=>M (gaugeOf i) (activeT i)) (actual_M_sym d χ).2
   change lower d χ (activeT i) (gaugeOf i)=lower d χ (gaugeOf i) (activeT i) at H
   rw [H,C]
 refine ⟨actual_row_two d χ F _ _ _ hga _ _ FG C ?_,actual_row_two d χ F _ _ _ hga _ _ C' FU ?_,actual_row_one d χ F _ _ FV ?_⟩
 · intro n ng na;exact actual_lower_off_support d χ _ _ ng.symm (by rwa [G])
 · intro n ng na;exact actual_lower_off_support d χ _ _ na.symm (by rwa [A])
 · intro n hn;exact actual_lower_inactive d χ _ _ hn.symm hp
/-- The other nine gauge rows are literally single-slot; no tensor
kinetic source for a mixed gauge component. -/
theorem actual_MF_mixed(d:Vec)(tp:∀i,0<d i)(χ:ℝ)(g:Pair15)(hm:mixed g=true)(F:Idx→F2):lowerFields d χ F (.inl g)=(1/(d (aOf g)*d (bOf g))^2)•F (.inl g):=by
 exact actual_row_one d χ F _ _ (actual_mixed_gauge_norm d tp χ g hm) (fun n hn=>actual_mixed_gauge_isolation d χ g hm n hn)
end Fields
#print axioms actual_MF_block
#print axioms actual_MF_mixed
end AdS5CFT4.Moduli.ChiralE6
