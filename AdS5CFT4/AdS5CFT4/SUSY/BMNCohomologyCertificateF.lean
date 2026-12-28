import AdS5CFT4.SUSY.BMNCohomologyCertificateSound
/-! Soundness of the sparse projected certificate for the entire
field-strength part of Q, and hence all possible preimages in the
complete polynomial truncation. Coefficients are extracted from
arbitrary scalar polynomials, not assumed homogeneous. The f=0
projection is handled for every input f monomial by its literal
exponent-decrement law; no artificial restriction of the domain. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology

lemma Fpiece_sound(w:WTerm)(r:Removal)(c a:I)(e:E):
 evaluate (Fpiece w r c a) e=(w.sign:ℂ)*(r.sign:ℂ)*(eps c a (lab r.j).2:ℂ)*
  (Phi (idx ((lab r.j).1,a))*readL r.rest e).coeff (pows w.bos):=by
 rw [coeff_strip]
 unfold Fpiece
 cases H:strip (idx ((lab r.j).1,a)) w.bos with
 | none=>simp [evaluate,H]
 | some b=>simp [evaluate_cons,evaluate_nil,termRead_apply,val_apply,H,Int.cast_mul] <;>ring
lemma Frem_sound(w:WTerm)(r:Removal)(c:I)(e:E):
 evaluate (colors.flatMap (Fpiece w r c)) e=(w.sign:ℂ)*
  ((r.sign:R)*fvec c (lab r.j)*readL r.rest e).coeff (pows w.bos):=by
 rw [evaluate_flatMap]
 simp_rw [Fpiece_sound]
 rw [colors_sum]
 have E:(r.sign:R)*fvec c (lab r.j)*readL r.rest e=
   ∑a:I,(r.sign:R)*((eps c a (lab r.j).2:R)*(Phi (idx ((lab r.j).1,a))*readL r.rest e)):=by
  unfold fvec
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [phi_idx]
  ring
 rw [E,MvPolynomial.coeff_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro a ha
 rw [coeff_int_mul,coeff_int_mul]
 ring
lemma mul_sum_list{X:Type*}(l:List X)(g:X→ℂ)(c:ℂ):
 (l.map (fun r=>c*g r)).sum=c*(l.map g).sum:=by
 induction l <;>simp [*,mul_add]
theorem compileF_sound(c:I)(ts:List WTerm)(e:E):
 evaluate (compileF c ts) e=evaluate ts (wedge c e):=by
 unfold compileF
 rw [evaluate_flatMap]
 change (ts.map (fun w=>evaluate ((removals w.odd).flatMap
  (fun r=>colors.flatMap (Fpiece w r c))) e)).sum=(ts.map (fun w=>termRead w (wedge c e))).sum
 congr 1
 apply List.map_congr_left
 intro w hw
 rw [evaluate_flatMap]
 simp_rw [Frem_sound]
 rw [termRead_apply,val_apply,read_wedge,mul_sum_list]
 congr 1
 simpa only [List.map_map,Function.comp_def,MvPolynomial.lcoeff_apply] using (map_list_sum (MvPolynomial.lcoeff ℂ (pows w.bos))
  ((removals w.odd).map (fun r=>(r.sign:R)*fvec c (lab r.j)*readL r.rest e))).symm
theorem witness_F(c:I)(e:E):evaluate witness (wedge c e)=0:=by
 rw [←compileF_sound,←compress_eval,F_certificate,evaluate_nil]
def certMark:A→+ℂ where
 toFun a:=evaluate witness (a 0)
 map_zero':=(evalHom witness).map_zero
 map_add' a b:=(evalHom witness).map_add (a 0) (b 0)
lemma certMark_single_K(m:Exp)(e:E):certMark (Finsupp.single m (Koszul e))=0:=by
 change evaluate witness ((Finsupp.single m (Koszul e)) 0)=0
 by_cases h:m=0
 · subst m;rw [Finsupp.single_eq_same,witness_K]
 · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
   exact (evalHom witness).map_zero
lemma certMark_single_F(c:I)(m:Exp)(e:E):certMark (Finsupp.single m (wedge c e))=0:=by
 change evaluate witness ((Finsupp.single m (wedge c e)) 0)=0
 by_cases h:m=0
 · subst m;rw [Finsupp.single_eq_same,witness_F]
 · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
   exact (evalHom witness).map_zero
theorem certMark_exact(a:A):certMark (Q a)=0:=by
 induction a using Finsupp.induction_linear with
 | zero=>simp
 | add a b ha hb=>rw [map_add,map_add,ha,hb,add_zero]
 | single m e=>
  rw [Q_single,map_add,certMark_single_K,map_sum,zero_add]
  apply Finset.sum_eq_zero
  intro c hc
  rw [Nat.cast_smul_eq_nsmul,map_nsmul,certMark_single_F,nsmul_zero]
#print axioms compileF_sound
#print axioms certMark_exact
end AdS5CFT4.SUSY.BMNCohomology
