import AdS5CFT4.SUSY.SL21FiniteReturn
/-! Return supercharge with real coefficients fixed by the
one-particle divided-jet action. The composition is twice
the identity on the entire actual twist-four level-two
scalar trace span, including all finite-rank trace relations.
No nonzero scalar state in this span can be lost by lowering. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL21Finite
open AdS5CFT4.SUSY.SL2Finite (Poly T4 T2 T22 T4_cycle T2_swap)
local notation "oldSA" => AdS5CFT4.SUSY.SL2Finite.SA
local notation "oldSB" => AdS5CFT4.SUSY.SL2Finite.SB
local notation "oldSC" => AdS5CFT4.SUSY.SL2Finite.SC
local notation "oldDA" => AdS5CFT4.SUSY.SL2Finite.DA
local notation "oldDB" => AdS5CFT4.SUSY.SL2Finite.DB
local notation "oldDC" => AdS5CFT4.SUSY.SL2Finite.DC
lemma uA(N:ℕ):up N (SA N)=(2:ℂ) • oldSA N:=by
 unfold SA AdS5CFT4.SUSY.SL2Finite.SA
 rw [upT4]
 norm_num [qWeight,dest]
 rw [T4_cycle N 2 0 0 0]
lemma uB(N:ℕ):up N (SB N)=oldSB N:=by
 unfold SB AdS5CFT4.SUSY.SL2Finite.SB
 rw [upT4]
 norm_num [qWeight,dest]
 rw [T4_cycle N 1 1 0 0,T4_cycle N 1 0 0 1]
lemma uC(N:ℕ):up N (SC N)=oldSC N:=by
 unfold SC AdS5CFT4.SUSY.SL2Finite.SC
 rw [upT4]
 norm_num [qWeight,dest]
 rw [T4_cycle N 1 0 1 0]
lemma uD(N:ℕ):up N (SD N)=oldSB N:=by
 unfold SD AdS5CFT4.SUSY.SL2Finite.SB
 rw [upT4]
 norm_num [qWeight,dest]
 rw [T4_cycle N 1 0 0 1]
lemma uE(N:ℕ):up N (DE N)=(2:ℂ) • oldDA N:=by
 unfold DE AdS5CFT4.SUSY.SL2Finite.DA
 rw [upT22]
 norm_num [qWeight,dest]
 unfold T22
 rw [T2_swap N 2 0,mul_comm (T2 N 0 2)]
lemma uF(N:ℕ):up N (DF N)=oldDB N:=by
 unfold DF AdS5CFT4.SUSY.SL2Finite.DB
 rw [upT22]
 norm_num [qWeight,dest]
 unfold T22
 rw [mul_comm]
lemma uG(N:ℕ):up N (DG N)=oldDC N:=by
 unfold DG AdS5CFT4.SUSY.SL2Finite.DC
 rw [upT22]
 norm_num [qWeight,dest]
 unfold T22
 rw [T2_swap N 1 0]
theorem returnWord(N:ℕ)(j:Fin 6):up N (Qpoly (oldWords N j))=(2:ℂ) • oldWords N j:=by
 fin_cases j
 · change up N (Qpoly (oldSA N))=(2:ℂ) • oldSA N
   rw [Q_SA,uA]
 · change up N (Qpoly (oldSB N))=(2:ℂ) • oldSB N
   rw [Q_SB,map_add,uB,uD,two_smul]
 · change up N (Qpoly (oldSC N))=(2:ℂ) • oldSC N
   rw [Q_SC,up_smul,uC]
 · change up N (Qpoly (oldDA N))=(2:ℂ) • oldDA N
   rw [Q_DA,uE]
 · change up N (Qpoly (oldDB N))=(2:ℂ) • oldDB N
   rw [Q_DB,up_smul,uF]
 · change up N (Qpoly (oldDC N))=(2:ℂ) • oldDC N
   rw [Q_DC,up_smul,uG]
theorem returnSpan(N:ℕ)(v:Fin 6→ℂ):
 up N (Qpoly (∑j,v j • oldWords N j))=(2:ℂ) • (∑j,v j • oldWords N j):=by
 change _=_
 rw [show Qpoly (∑j,v j • oldWords N j)=∑j,v j • Qpoly (oldWords N j) from by
      change Qlin N _=_
      simp only [map_sum,map_smul];rfl]
 simp only [map_sum,up_smul,returnWord,Finset.smul_sum,smul_smul,mul_comm]
theorem partner_nonzero{N:ℕ}{v:Fin 6→ℂ}(h:(∑j,v j • oldWords N j)≠0):
 Qpoly (∑j,v j • oldWords N j)≠0:=by
 intro Q0
 have E:=returnSpan N v
 rw [Q0,map_zero,eq_comm,smul_eq_zero] at E
 rcases E with E|E
 · norm_num at E
 · exact h E
theorem actual_partner{N:ℕ}(hN:0<N){v:Fin 6→ℂ}{γ:ℂ}
 (h:(∑j,v j • oldWords N j)≠0)
 (E:AdS5CFT4.SUSY.SL2Finite.H (∑j,v j • oldWords N j)=γ • (∑j,v j • oldWords N j)):
 Qpoly (∑j,v j • oldWords N j)≠0 ∧
 H (Qpoly (∑j,v j • oldWords N j))=γ • Qpoly (∑j,v j • oldWords N j):=by
 refine ⟨partner_nonzero h,?_⟩
 rw [wardSpan hN,E,Q_smul]
#print axioms returnSpan
#print axioms partner_nonzero
#print axioms actual_partner
end AdS5CFT4.SUSY.SL21Finite
