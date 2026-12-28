import AdS5CFT4.SUSY.MWFierzTableA

/-! Derive the S table from the actual A factor by the exact
Clifford identity, instead of separately expanding each
intrinsic 4x4 product. All numeric coefficient checks involve
only bounded exact integer pairs. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWFierz
open IIBSpin SchurKK

lemma S_castrule(i:Fin 4):JS*τ i.castSucc=(-Complex.I) • (JA*ga i.succ):=by
 rw [JS_factor,τ_cast,mul_smul_comm,neg_mul,smul_neg,←neg_smul]
 have H:(JA*Γ 0)*(Γ 0*Γ i.succ)=JA*Γ i.succ:=by
  rw [show (JA*Γ 0)*(Γ 0*Γ i.succ)=JA*(Γ 0*Γ 0)*Γ i.succ by noncomm_ring,
    gamma_square,mul_one]
 rw [H,ga,scaleA,if_neg (Fin.succ_ne_zero i),one_smul]
lemma S_lastrule:JS*τ (Fin.last 4)=JA:=by
 rw [JS_factor,τ_last,neg_mul_neg,mul_assoc,gamma_square,mul_one]
lemma tabS_cast(i:Fin 4)(a b:Fin 4):
 tabS i.castSucc a b=zmul (0,-1) (tabA i.succ a b):=by
 fin_cases i <;> fin_cases a <;> revert b <;> decide
lemma tabS_last(a b:Fin 4):tabS (Fin.last 4) a b=tabJA a b:=by fin_cases a <;> revert b <;> decide
lemma eval_negI(z:ZC):ev (zmul (0,-1) z)=(-Complex.I)*ev z:=by
 unfold ev zmul
 push_cast
 ring_nf
 simp [Complex.I_sq]
lemma S_read(i:Fin 5)(p q:Spin):(JS*τ i) p q=ev (tabS i (code p) (code q)):=by
 refine Fin.lastCases ?_ (fun j=>?_) i
 · rw [S_lastrule,tabS_last,JA_read]
 · rw [S_castrule,Matrix.smul_apply,smul_eq_mul,A_read,tabS_cast,eval_negI]
#print axioms S_read
end AdS5CFT4.SUSY.MWFierz
