import AdS5CFT4.SUSY.BMNCohomologyCertificateData
/-! Soundness of the sparse coefficient certificate's Koszul part.
Every operation here is an identity on arbitrary genuine exterior
polynomials, including polynomial terms outside the target weights.
Thus its finite data do not presume a truncated set of preimages. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology

def val(b o:List Slot):E→+ℂ:=
 (MvPolynomial.lcoeff ℂ (pows b)).toAddMonoidHom.comp (readL o).toAddMonoidHom
lemma val_apply(b o:List Slot)(e:E):val b o e=(readL o e).coeff (pows b):=rfl
def termRead(w:WTerm):E→+ℂ where
 toFun e:=(w.sign:ℂ)*val w.bos w.odd e
 map_zero':=by simp
 map_add' e z:=by simp [mul_add,map_add]
lemma termRead_apply(w:WTerm)(e:E):termRead w e=(w.sign:ℂ)*val w.bos w.odd e:=rfl
def evaluate(ts:List WTerm)(e:E):ℂ:=(ts.map (fun w=>termRead w e)).sum
lemma evaluate_nil(e:E):evaluate [] e=0:=rfl
lemma evaluate_cons(w:WTerm)(ts:List WTerm)(e:E):
 evaluate (w::ts) e=termRead w e+evaluate ts e:=rfl
lemma evaluate_append(ts us:List WTerm)(e:E):
 evaluate (ts++us) e=evaluate ts e+evaluate us e:=by simp [evaluate,List.sum_append]
lemma evaluate_flatMap{X:Type*}(ls:List X)(f:X→List WTerm)(e:E):
 evaluate (ls.flatMap f) e=(ls.map (fun x=>evaluate (f x) e)).sum:=by
 induction ls with
 | nil=>rfl
 | cons a l ih=>simp [List.flatMap_cons,evaluate_append,ih]
def evalHom(ts:List WTerm):E→+ℂ where
 toFun:=evaluate ts
 map_zero':=by simp [evaluate]
 map_add' e z:=by
  induction ts with
  | nil=>simp [evaluate]
  | cons w ts ih=>simp only [evaluate_cons,map_add,ih];abel
lemma slots_sum{M:Type*}[AddCommMonoid M](g:Slot→M):
 (slots.map g).sum=∑j:Slot,g j:=by simp [slots,Fin.sum_univ_succ] <;>abel
lemma colors_sum{M:Type*}[AddCommMonoid M](g:I→M):
 (colors.map g).sum=∑j:I,g j:=by simp [colors,Fin.sum_univ_three] <;>abel

lemma addTerm_eval(w:WTerm)(ts:List WTerm)(e:E):
 evaluate (addTerm w ts) e=termRead w e+evaluate ts e:=by
 induction ts with
 | nil=>
  by_cases h:w.sign=0
  · simp [addTerm,h,evaluate,termRead_apply]
  · simp [addTerm,h,evaluate]
 | cons j l ih=>
  by_cases h:w.bos=j.bos∧w.odd=j.odd
  · by_cases hz:w.sign+j.sign=0
    · rw [addTerm,if_pos h,if_pos hz,evaluate_cons,termRead_apply,termRead_apply,h.1,h.2]
      have H:(w.sign:ℂ)+(j.sign:ℂ)=0:=by exact_mod_cast hz
      rw [←add_assoc,←add_mul,H,zero_mul,zero_add]
    · rw [addTerm,if_pos h,if_neg hz]
      simp only [evaluate_cons,termRead_apply,h.1,h.2,Int.cast_add]
      ring
  · simp only [addTerm,if_neg h,evaluate_cons,ih]
    abel
theorem compress_eval(ts:List WTerm)(e:E):evaluate (compress ts) e=evaluate ts e:=by
 induction ts with
 | nil=>rfl
 | cons w l ih=>
  change evaluate (addTerm w (compress l)) e=_
  rw [addTerm_eval,ih,evaluate_cons]

lemma coeff_int_mul(l:List Slot)(z:ℤ)(p:R):((z:R)*p).coeff (pows l)=(z:ℂ)*p.coeff (pows l):=by
 have H:(z:R)=MvPolynomial.C (z:ℂ):=(map_intCast (MvPolynomial.C:ℂ→+*R) z).symm
 rw [H,MvPolynomial.coeff_C_mul]
lemma Kpiece_sound(w:WTerm)(j a b:Slot)(sg:ℤ)(e:E):
 evaluate (Kpiece w j a b sg) e=(w.sign:ℂ)*(sg:ℂ)*
  val w.bos w.odd ((Phi a*Phi b) • pick (lab j) e):=by
 rw [val_apply,map_smul,smul_eq_mul]
 change evaluate (Kpiece w j a b sg) e=(w.sign:ℂ)*(sg:ℂ)*
   ((Phi a*Phi b)*readL (j::w.odd) e).coeff (pows w.bos)
 rw [read_push]
 rw [show Phi a*Phi b*((push j w.odd).1*readL (push j w.odd).2 e)=
    ((push j w.odd).1:R)*(Phi a*(Phi b*readL (push j w.odd).2 e)) by ring,
    coeff_int_mul,coeff_strip]
 unfold Kpiece
 cases h:strip a w.bos with
 | none=>simp [evaluate,h]
 | some l=>
  simp only [h,Option.elim_some]
  rw [coeff_strip]
  cases H:strip b l with
  | none=>simp [evaluate,H]
  | some t=>simp [evaluate_cons,evaluate_nil,termRead_apply,val_apply,H,Int.cast_mul] <;>ring
lemma Kpieces_sound(w:WTerm)(j:Slot)(e:E):
 evaluate (Kpieces w j) e=termRead w (qval (lab j).1 (lab j).2 • pick (lab j) e):=by
 rcases h:lab j with ⟨m,c⟩
 simp only [Kpieces,h,evaluate_append,Kpiece_sound,phi_idx,Int.cast_one,Int.cast_neg,one_mul,mul_neg]
 rw [termRead_apply,qval_cyclic,sub_smul,map_sub]
 ring
theorem compileK_sound(ts:List WTerm)(e:E):evaluate (compileK ts) e=evaluate ts (Koszul e):=by
 unfold compileK
 rw [evaluate_flatMap]
 change (ts.map (fun w=>evaluate (slots.flatMap (Kpieces w)) e)).sum=
   (ts.map (fun w=>termRead w (Koszul e))).sum
 congr 1
 apply List.map_congr_left
 intro w hw
 rw [evaluate_flatMap]
 simp_rw [Kpieces_sound]
 rw [slots_sum,K_sum,map_sum]
theorem witness_K(e:E):evaluate witness (Koszul e)=0:=by
 rw [←compileK_sound,←compress_eval,K_certificate,evaluate_nil]
#print axioms compress_eval
#print axioms compileK_sound
#print axioms witness_K
end AdS5CFT4.SUSY.BMNCohomology
