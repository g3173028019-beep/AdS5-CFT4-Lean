import AdS5CFT4.SUSY.CompactMixedFlavorSUSY
/-! Reuse the genuine measured super-Bargmann algebra from the
finite-color Sylvester work solely as a finite oscillator-index
algebra. Here a subset of its labels denotes transverse
worldsheet directions, not gauge colors or trace invariants.
All CCR/CAR terms are the checked actual operators. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.PPWaveDynamical
open CompactMixed
set_option backward.isDefEq.respectTransparency true
def sTerm{N:ℕ}(p:Color N):Op N:=BC p*FA p
def tTerm{N:ℕ}(p:Color N):Op N:=FC p*BA p
def occTerm{N:ℕ}(p:Color N):Op N:=BC p*BA p+FC p*FA p
theorem st_anti{N:ℕ}(p q:Color N):anti (sTerm p) (tTerm q)=
 if p=q then occTerm p else 0:=by
 unfold sTerm tTerm
 rw [anti_mul_first_odd,Sterm_FC,Sterm_BA]
 by_cases E:p=q
 · subst q
   apply LinearMap.ext;intro v
   simp [δ,occTerm,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.neg_apply,map_neg]
 · apply LinearMap.ext;intro v
   simp [δ,E,Ne.symm E,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.neg_apply]
theorem ss_anti{N:ℕ}(p q:Color N):anti (sTerm p) (sTerm q)=0:=by
 unfold sTerm
 rw [anti_mul_first_even,Sterm_BC,Sterm_FA,zero_mul,mul_zero,add_zero]
lemma st_adj{N:ℕ}(p:Color N):Adj (sTerm p) (tTerm p):=
 Adj_mul (BC_adjoint p) (Adj_symm (FC_adjoint p))
theorem tt_anti{N:ℕ}(p q:Color N):anti (tTerm p) (tTerm q)=0:=by
 have E:=Adj_add (Adj_mul (st_adj q) (st_adj p)) (Adj_mul (st_adj p) (st_adj q))
 change Adj (anti (sTerm q) (sTerm p)) (anti (tTerm p) (tTerm q)) at E
 rw [ss_anti] at E
 exact Adj_unique E Adj_zero
def Ssel{N:ℕ}(s:Finset (Color N)):Op N:=∑i∈s,sTerm i
def Tsel{N:ℕ}(s:Finset (Color N)):Op N:=∑i∈s,tTerm i
def occSel{N:ℕ}(s:Finset (Color N)):Op N:=∑i∈s,occTerm i
theorem selST{N:ℕ}(s:Finset (Color N)):anti (Ssel s) (Tsel s)=occSel s:=by
 unfold Ssel Tsel occSel
 simp_rw [anti_sumL,anti_sumR,st_anti]
 apply Finset.sum_congr rfl;intro i hi
 simp [Finset.sum_ite_eq,Finset.sum_ite_eq',hi]
theorem selSS{N:ℕ}(s:Finset (Color N)):anti (Ssel s) (Ssel s)=0:=by
 unfold Ssel
 simp_rw [anti_sumL,anti_sumR,ss_anti,Finset.sum_const_zero]
theorem selTT{N:ℕ}(s:Finset (Color N)):anti (Tsel s) (Tsel s)=0:=by
 unfold Tsel
 simp_rw [anti_sumL,anti_sumR,tt_anti,Finset.sum_const_zero]
lemma sSel_sq{N:ℕ}(s:Finset (Color N)):Ssel s*Ssel s=0:=by
 have E:=selSS s
 rw [anti,←two_smul ℂ] at E
 exact smul_right_injective (Op N) (show (2:ℂ)≠0 by norm_num) (by simpa using E)
lemma tSel_sq{N:ℕ}(s:Finset (Color N)):Tsel s*Tsel s=0:=by
 have E:=selTT s
 rw [anti,←two_smul ℂ] at E
 exact smul_right_injective (Op N) (show (2:ℂ)≠0 by norm_num) (by simpa using E)
def realCharge{N:ℕ}(s:Finset (Color N))(t:ℝ):Op N:=
 (Complex.I*(t:ℂ)) • (Ssel s-Tsel s)
def wsH{N:ℕ}(s:Finset (Color N))(t:ℝ):Op N:=
 ((t:ℂ)^2) • occSel s
theorem charge_square{N:ℕ}(s:Finset (Color N))(t:ℝ):
 realCharge s t*realCharge s t=wsH s t:=by
 unfold realCharge wsH
 rw [smul_mul_assoc,mul_smul_comm,smul_smul]
 have E:(Ssel s-Tsel s)*(Ssel s-Tsel s)= -occSel s:=by
  apply LinearMap.ext
  intro v
  have S:=LinearMap.congr_fun (sSel_sq s) v
  have T:=LinearMap.congr_fun (tSel_sq s) v
  have R:=LinearMap.congr_fun (selST s) v
  change Ssel s (Ssel s v)=0 at S
  change Tsel s (Tsel s v)=0 at T
  change Ssel s (Tsel s v)+Tsel s (Ssel s v)=occSel s v at R
  change (Ssel s-Tsel s) ((Ssel s-Tsel s) v)= -(occSel s v)
  simp only [LinearMap.sub_apply,map_sub,S,T]
  rw [←R]
  abel
 rw [E]
 have C:-(Complex.I*(t:ℂ)*(Complex.I*(t:ℂ)))=(t:ℂ)^2:=by
  ring_nf;rw [Complex.I_sq];ring
 apply LinearMap.ext;intro v
 simp only [LinearMap.smul_apply,LinearMap.neg_apply,smul_neg,←neg_smul,C]
theorem charge_selfadjoint{N:ℕ}(s:Finset (Color N))(t:ℝ):
 Adj (realCharge s t) (realCharge s t):=by
 have E:Adj (Ssel s) (Tsel s):=by
  unfold Ssel Tsel;apply Adj_sum;intro i _;exact st_adj i
 have H:=Adj_sub E (Adj_symm E)
 intro u v
 simp only [realCharge,LinearMap.smul_apply,gram_smul_left,gram_smul_right,H u v]
 simp [Complex.star_def,gram_sub_right]
 ring
#print axioms selST
#print axioms selSS
#print axioms selTT
#print axioms charge_square
#print axioms charge_selfadjoint
end AdS5CFT4.SUSY.PPWaveDynamical
