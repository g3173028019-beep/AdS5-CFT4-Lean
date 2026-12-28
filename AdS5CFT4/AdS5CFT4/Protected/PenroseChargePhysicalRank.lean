import AdS5CFT4.Protected.PenroseChargeAssembly
noncomputable section
namespace AdS5CFT4.Protected.PenroseCharge
open MvPolynomial Finset
open scoped Classical
def physicalSupport(J r:ℕ)(p:P):Prop:=∀e:A→₀ℕ,p.coeff e≠0→e.degree=J+r ∧ e 0=J+e 1
lemma assembled_support(J r:ℕ)(f:TShell r):physicalSupport J r (assemble J r f):=by
 intro e he
 let m:E2:=(expSplit e).1
 let d:E4:=(expSplit e).2
 have K:join m d=e:=expSplit.symm_apply_apply e
 have nz:((assembleQ J r f).coeff m).coeff d≠0:=by rw [←split_assemble J r f,split_coeff,K];exact he
 have h:m 0=J+m 1:=by
  by_contra h;rw [assembled_off J r f m h] at nz;exact nz (by simp)
 rw [assembled_coeff,if_pos h] at nz
 have B:2*m 1≤r:=by
  by_contra B;rw [row_finite J (m 1) r f.val f.property (by omega)] at nz;exact nz (by simp)
 have D:d.degree=r-2*m 1:=by
  by_contra D;exact nz ((row_hom J (m 1) r f.val f.property).coeff_eq_zero D)
 have E:=join_deg m d
 rw [K,h,D] at E
 exact ⟨by omega,by rw [←K,join_zero,join_one,h]⟩
lemma assembled_null(J r:ℕ)(f:TShell r):nullLap (assemble J r f)=0:=by
 apply split.injective;apply MvPolynomial.ext;intro m
 rw [map_zero,actual_null_row,split_assemble,assembled_coeff,assembled_coeff]
 simp only [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
 let v:=m+Finsupp.single (0:Fin 2) 1+Finsupp.single (1:Fin 2) 1
 have V0:v 0=m 0+1:=by simp [v]
 have V1:v 1=m 1+1:=by simp [v]
 have E:v 0=J+v 1↔m 0=J+m 1:=by rw [V0,V1];omega
 change C (4*((m 0:ℂ)+1)*((m 1:ℂ)+1))*(if v 0=J+v 1 then rowSeq J (v 1) f.val else 0)+lap4 (if m 0=J+m 1 then rowSeq J (m 1) f.val else 0)=0
 by_cases h:m 0=J+m 1
 · rw [if_pos (E.mpr h),if_pos h,V1]
   have K:4*((m 0:ℂ)+1)*((m 1:ℂ)+1)=rate J (m 1):=by rw [h];unfold rate;push_cast;ring
   rw [K,C_mul'];exact recurrence J (m 1) f.val
 · rw [if_neg (fun K=>h (E.mp K)),if_neg h,mul_zero,map_zero,add_zero]
lemma seed_hom(J r:ℕ)(p:P)(H:physicalSupport J r p):(readRow p J 0).IsHomogeneous r:=by
 intro d hd
 change (Finsupp.weight (fun _ : Fin 4 => (1:ℕ))) d=r
 rw [←Finsupp.degree_eq_weight_one]
 have nz:p.coeff (join (rowExp J 0) d)≠0:=by rw [←split_coeff];exact hd
 have E:=(H _ nz).1
 rw [join_deg,rowExp_zero,rowExp_one] at E
 omega
lemma actual_assembly_surj(J r:ℕ)(p:P)(H:physicalSupport J r p)(L:nullLap p=0):p∈angularSpace J r:=by
 let f:TShell r:=⟨readRow p J 0,seed_hom J r p H⟩
 have R(a:ℕ):readRow p J a=rowSeq J a f.val:=unique_rows J (readRow p J) (fun a=>checked_harmonic_recurrence p J a L) a
 refine ⟨f,?_⟩
 apply split.injective;apply MvPolynomial.ext;intro m
 rw [split_assemble,assembled_coeff]
 by_cases h:m 0=J+m 1
 · rw [if_pos h]
   let a:=m 1
   change rowSeq J a f.val=(split p).coeff m
   have E:m=rowExp J a:=rowExp_of_charge J m h
   rw [E];exact (R a).symm
 · rw [if_neg h]
   apply MvPolynomial.ext;intro d
   rw [split_coeff];simp only [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
   by_contra nz
   have E:=(H _ (Ne.symm nz)).2
   rw [join_zero,join_one] at E;exact h E
theorem actual_angular_space(J r:ℕ)(p:P):p∈angularSpace J r↔p.IsHomogeneous (J+r) ∧ charge p=C (J:ℂ)*p ∧ nullLap p=0:=by
 constructor
 · rintro ⟨f,rfl⟩
   have S:=assembled_support J r f
   refine ⟨?_,(actual_charge_coeff J _).mpr (fun d hd=>(S d hd).2),assembled_null J r f⟩
   intro d hd;change (Finsupp.weight (fun _ : A => (1:ℕ))) d=J+r;rw [←Finsupp.degree_eq_weight_one];exact (S d hd).1
 · rintro ⟨H,C0,L⟩
   refine actual_assembly_surj J r p (fun d hd=>⟨?_,(actual_charge_coeff J p).mp C0 d hd⟩) L
   have E:=H hd
   change (Finsupp.weight (fun _ : A => (1:ℕ))) d=J+r at E
   rwa [←Finsupp.degree_eq_weight_one] at E
#print axioms assembled_support
#print axioms assembled_null
#print axioms actual_assembly_surj
#print axioms actual_angular_space
end AdS5CFT4.Protected.PenroseCharge
