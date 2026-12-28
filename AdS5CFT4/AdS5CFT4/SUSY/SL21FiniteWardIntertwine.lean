import AdS5CFT4.SUSY.SL21FiniteWardWords
import AdS5CFT4.SUSY.SL21FiniteTraceSingle
import AdS5CFT4.SUSY.SL21FiniteTraceDouble
import AdS5CFT4.SUSY.SL2FiniteSpinTwoSpectrum
/-! Genuine finite-N one-loop intertwining of the selected
supercharge on the six true scalar trace polynomials, not
just agreement of planar spectral eigenvalues. All single
and double color trace join/split terms are retained. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.SL21Finite
open AdS5CFT4.SUSY.SL2Finite (Poly V V_sub physical_vertex_linear)
set_option backward.isDefEq.respectTransparency false
open AdS5CFT4.SUSY.SL2Finite (Hlin)
lemma H_sub{N:ℕ}(P Q:Poly 4 N):H (P-Q)=H P-H Q:=by
 simp only [H,V_sub,smul_sub,Finset.sum_sub_distrib]
lemma H_add{N:ℕ}(P Q:Poly 4 N):H (P+Q)=H P+H Q:=by
 have Vadd(a b c d:Fin 4):V a b c d (P+Q)=V a b c d P+V a b c d Q:=by
  obtain ⟨L,e⟩:=physical_vertex_linear (N:=N) a b c d
  simp only [←e,map_add]
 simp only [H,Vadd,smul_add,Finset.sum_add_distrib]
lemma H_smul{N:ℕ}(a:ℂ)(P:Poly 4 N):H (a • P)=a • H P:=by
 have Vs(i j k l:Fin 4):V i j k l (a • P)=a • V i j k l P:=by
  obtain ⟨L,e⟩:=physical_vertex_linear (N:=N) i j k l
  simp only [←e,map_smul]
 simp only [H,Vs,smul_smul,Finset.smul_sum]
 simp only [mul_assoc,mul_left_comm,mul_comm]
lemma H_zero{N:ℕ}:H (0:Poly 4 N)=0:=by
 have h:=H_smul (0:ℂ) (0:Poly 4 N)
 simpa using h
lemma Q_zero{N:ℕ}:Qpoly (0:Poly 3 N)=0:=by
 have h:=Q_smul (0:ℂ) (0:Poly 3 N)
 simpa using h
local notation "oldH" => AdS5CFT4.SUSY.SL2Finite.H
local notation "oldSA" => AdS5CFT4.SUSY.SL2Finite.SA
local notation "oldSB" => AdS5CFT4.SUSY.SL2Finite.SB
local notation "oldSC" => AdS5CFT4.SUSY.SL2Finite.SC
local notation "oldDA" => AdS5CFT4.SUSY.SL2Finite.DA
local notation "oldDB" => AdS5CFT4.SUSY.SL2Finite.DB
local notation "oldDC" => AdS5CFT4.SUSY.SL2Finite.DC
theorem wardSA {N:ℕ}(hN:0<N):H (Qpoly (oldSA N))=Qpoly (oldH (oldSA N)):=by
 simp only [AdS5CFT4.SUSY.SL2Finite.H_SA hN,Q_SA,H_SA hN,Q_add,Q_sub,Q_smul,Q_SB,Q_DC,Q_DB]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>try field_simp [E]<;>ring
theorem wardSB {N:ℕ}(hN:0<N):H (Qpoly (oldSB N))=Qpoly (oldH (oldSB N)):=by
 simp only [AdS5CFT4.SUSY.SL2Finite.H_SB hN,Q_SB,H_add,H_SB hN,H_SD hN,Q_add,Q_sub,Q_smul,Q_SA,Q_SC,Q_DB,Q_DA]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>try field_simp [E]<;>ring
theorem wardSC {N:ℕ}(hN:0<N):H (Qpoly (oldSC N))=Qpoly (oldH (oldSC N)):=by
 simp only [AdS5CFT4.SUSY.SL2Finite.H_SC hN,Q_SC,H_smul,H_SC hN,Q_add,Q_sub,Q_smul,Q_SB,Q_DA,Q_DC]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>try field_simp [E]<;>ring
theorem wardDA {N:ℕ}(hN:0<N):H (Qpoly (oldDA N))=Qpoly (oldH (oldDA N)):=by
 simp only [AdS5CFT4.SUSY.SL2Finite.H_DA hN,Q_DA,H_DE hN,Q_add,Q_sub,Q_smul,Q_DB,Q_SC,Q_SB]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>try field_simp [E]<;>ring
theorem wardDB {N:ℕ}(hN:0<N):H (Qpoly (oldDB N))=Qpoly (oldH (oldDB N)):=by
 simp only [AdS5CFT4.SUSY.SL2Finite.H_DB hN,Q_DB,H_smul,H_DF hN,Q_add,Q_sub,Q_smul,Q_DA,Q_SB,Q_SC]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 match_scalars<;>try field_simp [E]<;>ring
theorem wardDC {N:ℕ}(hN:0<N):H (Qpoly (oldDC N))=Qpoly (oldH (oldDC N)):=by
 simp only [AdS5CFT4.SUSY.SL2Finite.H_DC hN,Q_DC,H_smul,H_DG hN,smul_zero,Q_zero]
def oldWords(N:ℕ):Fin 6→Poly 3 N:=![oldSA N,oldSB N,oldSC N,oldDA N,oldDB N,oldDC N]
set_option backward.isDefEq.respectTransparency true in
theorem wardWord {N:ℕ}(hN:0<N)(j:Fin 6):H (Qpoly (oldWords N j))=Qpoly (oldH (oldWords N j)):=by
 fin_cases j
 · exact wardSA hN
 · exact wardSB hN
 · exact wardSC hN
 · exact wardDA hN
 · exact wardDB hN
 · exact wardDC hN
def Qlin(N:ℕ):Poly 3 N→ₗ[ℂ]Poly 4 N where
 toFun:=Qpoly
 map_add':=Q_add
 map_smul':=Q_smul
def mixedHlin(N:ℕ):Poly 4 N→ₗ[ℂ]Poly 4 N where
 toFun:=H
 map_add':=H_add
 map_smul':=H_smul
set_option backward.isDefEq.respectTransparency true in
theorem wardSpan {N:ℕ}(hN:0<N)(v:Fin 6→ℂ):
 H (Qpoly (∑j,v j • oldWords N j))=Qpoly (oldH (∑j,v j • oldWords N j)):=by
 change mixedHlin N (Qlin N (∑j,v j • oldWords N j))=Qlin N (Hlin 3 N (∑j,v j • oldWords N j))
 simp only [map_sum,map_smul]
 apply Finset.sum_congr rfl;intro j _
 apply congrArg (fun P=>v j • P)
 exact wardWord hN j
#print axioms wardSA
#print axioms wardSB
#print axioms wardSC
#print axioms wardDA
#print axioms wardDB
#print axioms wardDC
#print axioms wardSpan
end AdS5CFT4.SUSY.SL21Finite
