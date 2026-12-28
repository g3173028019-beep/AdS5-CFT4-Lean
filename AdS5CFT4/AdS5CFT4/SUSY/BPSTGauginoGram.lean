import AdS5CFT4.SUSY.BPSTGauginoModes
import AdS5CFT4.Localization.BPSTClifford
import Mathlib.Analysis.Complex.Basic

/-! Genuine profile Gram matrices and independence of the two
supersymmetric and two conformal parameters per Weyl flavor.
The displayed norms count the three actual color components, not
a guessed radial probability density; selected parameter modes
are not an index-theorem completeness claim. -/
noncomputable section
open scoped Matrix BigOperators
namespace AdS5CFT4.SUSY.BPSTGaugino
open AdS5CFT4.Localization.BPSTConnection AdS5CFT4.Localization.BPSTWeylSpin

theorem slash_gram (q:X):(slash q)ᴴ*slash q=n2 q • (1:M):=by
 rw [←AdS5CFT4.Localization.BPSTClifford.conjugate,
     AdS5CFT4.Localization.BPSTClifford.adj,Matrix.adjugate_mul,det]
 rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.ofReal_eq_complex_ofReal]

theorem SS_gram (r:ℝ)(q:X)(a:Fin 3):
 (SS r q a)ᴴ*SS r q a=(profile r q)^2 • (1:M):=by
 simp [SS,Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,qa_unitary,pow_two]

lemma SC_SS (r:ℝ)(q:X)(a:Fin 3):SC r q a=SS r q a*slash q:=by simp [SC,SS,Matrix.smul_mul]
theorem SC_gram (r:ℝ)(q:X)(a:Fin 3):
 (SC r q a)ᴴ*SC r q a=((profile r q)^2*n2 q) • (1:M):=by
 rw [SC_SS,Matrix.conjTranspose_mul]
 calc _=(slash q)ᴴ*((SS r q a)ᴴ*SS r q a)*slash q:=by simp [mul_assoc]
      _=_:=by rw [SS_gram,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,slash_gram,smul_smul]

theorem mixed_gram (r:ℝ)(q:X)(a:Fin 3):
 (SS r q a)ᴴ*SC r q a=(profile r q)^2 • slash q:=by
 rw [SC_SS,←mul_assoc,SS_gram,Matrix.smul_mul,Matrix.one_mul]

abbrev Vec2:=Fin 2→ℂ
def mode (r:ℝ)(q:X)(a:Fin 3)(u v:Vec2):Vec2:=
 SS r q a *ᵥ u+SC r q a *ᵥ v
lemma profile_ne {r:ℝ}(hr:0<r)(q:X):profile r q≠0:=by
 unfold profile;exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hr.ne')) (pow_ne_zero _ (dpos hr q).ne')
lemma selected_seed_injective {r:ℝ}(hr:0<r)(q:X)(u:Vec2)
 (h:SS r q 2 *ᵥ u=0):u=0:=by
 have hh:=congrArg (fun v:Vec2=>qa 2 *ᵥ v) h
 rw [Matrix.mulVec_mulVec,SS,Matrix.mul_smul,qa_invertible,smul_neg,Matrix.neg_mulVec,
  Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero,neg_eq_zero] at hh
 exact (smul_eq_zero.mp hh).resolve_left (profile_ne hr q)
lemma slash_zero:slash (0:X)=0:=by simp [slash]
def qunit:X:=![0,0,0,1]
lemma slash_unit:slash qunit=1:=by simp [slash,qunit,Fin.sum_univ_four,sig]

theorem parameters_independent {r:ℝ}(hr:0<r)(u v:Vec2)
 (h:∀q a,mode r q a u v=0):u=0 ∧ v=0:=by
 have H0:=h 0 2
 unfold mode at H0
 rw [SC_SS,slash_zero,mul_zero,Matrix.zero_mulVec,add_zero] at H0
 have hu:=selected_seed_injective hr 0 u H0
 have H1:=h qunit 2
 unfold mode at H1
 rw [hu,Matrix.mulVec_zero,zero_add,SC_SS,slash_unit,mul_one] at H1
 exact ⟨hu,selected_seed_injective hr qunit v H1⟩
abbrev Params:=(Fin 4→Vec2)×(Fin 4→Vec2)
def fourFlavor (r:ℝ)(p:Params)(q:X)(a:Fin 3)(A:Fin 4):Vec2:=
 mode r q a (p.1 A) (p.2 A)
theorem sixteen_independent {r:ℝ}(hr:0<r)(p:Params)
 (h:∀q a A,fourFlavor r p q a A=0):p=0:=by
 obtain ⟨u,v⟩:=p
 have H(A:Fin 4):u A=0 ∧ v A=0:=
  parameters_independent hr _ _ (fun q a=>h q a A)
 have hu:u=0:=funext fun A=>(H A).1
 have hv:v=0:=funext fun A=>(H A).2
 simp [hu,hv]
theorem parameter_count:Module.finrank ℂ Params=16:=by
 simp [Params,Vec2,Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_pi]

def colNorm (F:ℝ→X→Fin 3→M)(r:ℝ)(q:X)(j:Fin 2):ℝ:=
 ∑a:Fin 3,(((F r q a)ᴴ*F r q a) j j).re
theorem actual_colNorm (F:ℝ→X→Fin 3→M)(r:ℝ)(q:X)(j:Fin 2):
 colNorm F r q j=∑a:Fin 3,∑i:Fin 2,Complex.normSq (F r q a i j):=by
 unfold colNorm
 apply Finset.sum_congr rfl;intro a ha
 simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_re,
   Complex.normSq_apply,Fin.sum_univ_two,Complex.conj_re,Complex.conj_im] <;>ring
theorem colNormSS (r:ℝ)(q:X)(j:Fin 2):colNorm SS r q j=3*(profile r q)^2:=by
 unfold colNorm
 simp [SS_gram,Matrix.smul_apply,Matrix.one_apply,Finset.sum_const,Fintype.card_fin,Complex.smul_re,pow_two,Complex.mul_re]
theorem colNormSC (r:ℝ)(q:X)(j:Fin 2):colNorm SC r q j=3*(profile r q)^2*n2 q:=by
 unfold colNorm
 simp [SC_gram,Matrix.smul_apply,Matrix.one_apply,Finset.sum_const,Fintype.card_fin,Complex.smul_re,pow_two,Complex.mul_re]
 ring
#print axioms SS_gram
#print axioms SC_gram
#print axioms sixteen_independent
#print axioms parameter_count
#print axioms colNormSS
#print axioms colNormSC
end AdS5CFT4.SUSY.BPSTGaugino
