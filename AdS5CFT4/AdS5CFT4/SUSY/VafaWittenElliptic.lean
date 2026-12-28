import AdS5CFT4.SUSY.VafaWittenSymbol
/-! Every nonzero real covector: exact local principal-symbol
sequence of the VW deformation complex. This is per real
adjoint component; the genuine finite-dimensional colour
tensor factor does not change exactness. A global index
or moduli-space vanishing theorem is not inferred. -/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.VafaWitten
open KapustinWitten
theorem asdSymbol_surj{x:R4}(h:x≠0):Function.Surjective (asdSymbol x):=by
 intro a
 refine ⟨(norm2 x)⁻¹ • ((actualMatSymbol x)ᵀ).mulVec a,?_⟩
 rw [asd_read,Matrix.mulVec_smul,←asd_read,actual_right_inverse,smul_smul,inv_mul_cancel₀ (norm2_pos h).ne',one_smul]
lemma transpose_surj{x:R4}(h:x≠0):Function.Surjective ((actualMatSymbol x)ᵀ).mulVec:=by
 intro a
 refine ⟨(norm2 x)⁻¹ • asdSymbol x a,?_⟩
 rw [Matrix.mulVec_smul,actual_left_inverse,smul_smul,inv_mul_cancel₀ (norm2_pos h).ne',one_smul]
theorem pack_surj:Function.Surjective (fun p:ℝ×R3=>pack p.1 p.2):=by
 intro w
 have h:Real.sqrt 2≠0:=by positivity
 refine ⟨(w 0,![w 1/Real.sqrt 2,w 2/Real.sqrt 2,w 3/Real.sqrt 2]),?_⟩
 funext i;fin_cases i <;>simp [pack] <;>field_simp
theorem firstSym_surj{x:R4}(h:x≠0):Function.Surjective (fun p:ℝ×R3=>firstSym x p.1 p.2):=by
 intro a
 obtain ⟨w,rfl⟩:=transpose_surj h a
 obtain ⟨p,H⟩:=pack_surj w
 refine ⟨p,?_⟩
 change firstSym x p.1 p.2=_
 change pack p.1 p.2=w at H
 rw [first_read,H]
def symbolThree(x a:R4):R3:=fun i=>twiceSD x a (Fin.castLE (by decide : 3≤6) i)
theorem symbolThree_surj{x:R4}(h:x≠0):Function.Surjective (symbolThree x):=by
 intro b
 obtain ⟨a,E⟩:=asdSymbol_surj h (![0,b 0,b 1,b 2]:R4)
 refine ⟨a,?_⟩
 funext i
 fin_cases i
 · exact congrFun E 1
 · exact congrFun E 2
 · exact congrFun E 3
def gaugeSym(x:R4)(t:ℝ):R4×ℝ×R3:=(t • x,0,0)
def vwSym(x:R4)(p:R4×ℝ×R3):R4 × R3:=
 (firstSym x p.2.1 p.2.2,symbolThree x p.1)
theorem gaugeSymbol_injective{x:R4}(h:x≠0):Function.Injective (gaugeSym x):=by
 intro a b E
 have E':a • x=b • x:=congrArg Prod.fst E
 have q:(a-b) • x=0:=by rw [sub_smul,E',sub_self]
 exact sub_eq_zero.mp ((smul_eq_zero.mp q).resolve_right h)
theorem exact_middle{x:R4}(h:x≠0)(p:R4×ℝ×R3):
 vwSym x p=0↔∃t,gaugeSym x t=p:=by
 rcases p with ⟨a,c,b⟩
 constructor
 · intro E
   have F: firstSym x c b=0:=congrArg Prod.fst E
   have S:symbolThree x a=0:=congrArg Prod.snd E
   obtain ⟨rfl,rfl⟩:c=0∧b=0:=(first_zero_iff h _ _).mp F
   obtain ⟨t,T⟩:∃t,a=t • x:=(actual_gauge_kernel h _).mp (fun i=>congrFun S i)
   exact ⟨t,by rw [T];rfl⟩
 · rintro ⟨t,T⟩
   have A:a=t • x:=(congrArg Prod.fst T).symm
   have C:c=0:=(congrArg (fun p:R4×ℝ×R3=>p.2.1) T).symm
   have B:b=0:=(congrArg (fun p:R4×ℝ×R3=>p.2.2) T).symm
   rw [A,C,B]
   have F:firstSym x 0 0=0:=(first_zero_iff h _ _).2 ⟨rfl,rfl⟩
   have S:symbolThree x (t • x)=0:=funext ((actual_gauge_kernel h _).2 ⟨t,rfl⟩)
   exact Prod.ext F S
theorem vwSym_surjective{x:R4}(h:x≠0):Function.Surjective (vwSym x):=by
 rintro ⟨u,v⟩
 obtain ⟨⟨c,b⟩,E⟩:=firstSym_surj h u
 obtain ⟨a,F⟩:=symbolThree_surj h v
 exact ⟨(a,c,b),Prod.ext E F⟩
#print axioms gaugeSymbol_injective
#print axioms exact_middle
#print axioms vwSym_surjective
end AdS5CFT4.SUSY.VafaWitten
