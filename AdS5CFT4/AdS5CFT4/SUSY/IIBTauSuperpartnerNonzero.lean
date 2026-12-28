import AdS5CFT4.SUSY.IIBTauSuperpartnerClifford
/-! Supersymmetry image is not identically zero unless the
actual scalar P-gradient vanishes. A null gradient can kill
some supersymmetry parameters, but cannot kill all 16 packed
complex local Killing spinors. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
set_option backward.isDefEq.respectTransparency false
lemma slash_anticomm(p:Fin 5→ℂ)(i:Fin 5):
 ag i*slashA p+slashA p*ag i=(2*(η i:ℂ)*p i) • (1:M16):=by
 unfold slashA
 simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,←Finset.sum_add_distrib,←smul_add]
 change (∑j:Fin 5,p j • (ag i*ag j+ag j*ag i))=_
 simp only [ag_cliff,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true,smul_smul]
 congr 1;ring
theorem slash_zero_iff(p:Fin 5→ℂ):slashA p=0 ↔ p=0:=by
 constructor
 · intro h
   funext i
   have E:=slash_anticomm p i
   rw [h,mul_zero,zero_mul,add_zero] at E
   have F:((2*(η i:ℂ)*p i):ℂ)=0:=by
     have H:=congrFun (congrFun E ((Sum.inl (0:Fin 2),Sum.inl (0:Fin 2)):S16)) ((Sum.inl (0:Fin 2),Sum.inl (0:Fin 2)):S16)
     simpa [Matrix.smul_apply,Matrix.one_apply] using H.symm
   have e:(η i:ℂ)≠0:=by exact_mod_cast eta_unit i
   exact (mul_eq_zero.mp F).resolve_left (mul_ne_zero (by norm_num) e)
 · rintro rfl
   simp [slashA]
theorem all_image_zero_iff(p:Fin 5→ℂ):
 (∀v:V16,lambdaImage p (majorana16 v)=0) ↔ p=0:=by
 constructor
 · intro h
   apply (slash_zero_iff p).1
   apply Matrix.ext
   intro i j
   have E:=h (majorana16 (Pi.single j 1))
   rw [majorana16_twice,lambdaImage,smul_eq_zero] at E
   have J:=E.resolve_left Complex.I_ne_zero
   have F:=congrFun J i
   simpa [Matrix.mulVec,dotProduct,Pi.single_apply,Finset.sum_ite_eq',Finset.sum_ite_eq] using F
 · rintro rfl v
   simp [lambdaImage,slashA]
#print axioms slash_zero_iff
#print axioms all_image_zero_iff
end AdS5CFT4.SUSY.IIBSpin
