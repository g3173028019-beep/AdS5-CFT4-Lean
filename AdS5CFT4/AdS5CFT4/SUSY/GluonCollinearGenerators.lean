import AdS5CFT4.SUSY.GluonCollinearGram
import AdS5CFT4.SUSY.SingletonPhysicalGenerators
/-! Derive the actual collinear translation and conformal
lowering coefficients from the unrestricted BPS-free singleton
creation/annihilation operators. For the gluon divided jet,
K n = (n+2)·(n−1)-jet, not the scalar coefficient n. -/
noncomputable section
namespace AdS5CFT4.SUSY.GluonCollinear
open Singleton
set_option backward.isDefEq.respectTransparency false
lemma f_raise_raw(n:ℕ):
 P 0 0 (basis (fLabel n))=basis (fLabel (n+1)):=by
 unfold fLabel
 rw [P_basis]
 congr 1
 apply Prod.ext
 · ext i;rcases i with i|i<;>fin_cases i<;>simp [f_a,f_b,aStep,bStep,Finsupp.add_apply,Finsupp.single_apply]<;>omega
 · rfl
lemma f_remove(n:ℕ):fOcc (n+1)-aStep 0-bStep 0=fOcc n:=by
 ext i;rcases i with i|i<;>fin_cases i<;>
  simp [f_a,f_b,aStep,bStep,Finsupp.tsub_apply,Finsupp.single_apply]
lemma f_lower_raw(n:ℕ):
 K 0 0 (basis (fLabel (n+1)))=((n+1:ℂ)*(n+3)) • basis (fLabel n):=by
 unfold fLabel K
 rw [Module.End.mul_apply,annih_basis,map_smul,annih_basis,smul_smul]
 have L:(fOcc (n+1)-aStep 0) (.inr (0:Fin 2))=n+1:=by simp [aStep,Finsupp.tsub_apply,f_b,Finsupp.single_apply]
 rw [f_a,if_pos rfl,←aStep,←bStep,L,f_remove]
 push_cast
 congr 1
 ring
theorem f_raise(n:ℕ):P 0 0 (fDiv n)=(n+1:ℂ) • fDiv (n+1):=by
 unfold fDiv
 rw [map_smul,f_raise_raw,smul_smul,Nat.factorial_succ]
 have H:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 have E:(n+1:ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero n
 push_cast
 congr 1
 field_simp [H,E]
theorem f_lower(n:ℕ):K 0 0 (fDiv (n+1))=(n+3:ℂ) • fDiv n:=by
 unfold fDiv
 rw [map_smul,f_lower_raw,smul_smul,smul_smul,Nat.factorial_succ]
 have H:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 have E:(n+1:ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero n
 push_cast
 congr 1
 field_simp [H,E]
theorem f_low0:K 0 0 (fDiv 0)=0:=by
 unfold fDiv fLabel K
 rw [map_smul,Module.End.mul_apply,annih_basis,map_smul,annih_basis,smul_smul]
 simp [fOcc,aStep,Finsupp.tsub_apply,Finsupp.single_apply]
#print axioms f_raise
#print axioms f_lower
#print axioms f_low0
end AdS5CFT4.SUSY.GluonCollinear
