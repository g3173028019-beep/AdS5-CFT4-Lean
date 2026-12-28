import AdS5CFT4.SUSY.SL21FiniteSupercharge
import AdS5CFT4.SUSY.SL2FiniteSpinTwoSingle
/-! The physical six ordered trace structures from total
derivative level two map to literal one-odd trace structures.
This is the actual singlet differential, including every
occurrence and color projection. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL21Finite
open AdS5CFT4.SUSY.SL2Finite (Poly Mat Coord Ix PE ic S)
open AdS5CFT4.SUSY.SL2Finite (T4 T2 T22 cut3 cut1 δ d_T4 d_T2)
set_option backward.isDefEq.respectTransparency false
namespace Old
end Old
local notation "oldSA" => AdS5CFT4.SUSY.SL2Finite.SA
local notation "oldSB" => AdS5CFT4.SUSY.SL2Finite.SB
local notation "oldSC" => AdS5CFT4.SUSY.SL2Finite.SC
local notation "oldDA" => AdS5CFT4.SUSY.SL2Finite.DA
local notation "oldDB" => AdS5CFT4.SUSY.SL2Finite.DB
local notation "oldDC" => AdS5CFT4.SUSY.SL2Finite.DC
lemma cut000 {N:ℕ}(p:Ix N):cutB N (cut3 p 0 0 0)=trace (PE (ic 2 N) p*S 0*S 0*S 0) := cut3_even p 0 0 0
lemma cut100 {N:ℕ}(p:Ix N):cutB N (cut3 p 1 0 0)=trace (PE (ic 2 N) p*S 1*S 0*S 0) := cut3_even p 1 0 0
lemma cut010 {N:ℕ}(p:Ix N):cutB N (cut3 p 0 1 0)=trace (PE (ic 2 N) p*S 0*S 1*S 0) := cut3_even p 0 1 0
lemma cut001 {N:ℕ}(p:Ix N):cutB N (cut3 p 0 0 1)=trace (PE (ic 2 N) p*S 0*S 0*S 1) := cut3_even p 0 0 1
lemma cut0 {N:ℕ}(p:Ix N):cutB N (cut1 p 0)=trace (PE (ic 2 N) p*S 0) := cut1_even p 0
lemma cut1r {N:ℕ}(p:Ix N):cutB N (cut1 p 1)=trace (PE (ic 2 N) p*S 1) := cut1_even p 1
lemma cut00 {N:ℕ}:cutB N (T2 N 0 0)=trace (S 0*S 0) := cutT2 0 0
lemma cut01 {N:ℕ}:cutB N (T2 N 0 1)=trace (S 0*S 1) := cutT2 0 1
lemma cut10 {N:ℕ}:cutB N (T2 N 1 0)=trace (S 1*S 0) := cutT2 1 0
lemma qvecSA (N:ℕ):SbarVec (oldSA N)=vec4 1 0 0 0:=by
 funext q;rcases q with ⟨m,p⟩;fin_cases m <;>
  norm_num [AdS5CFT4.SUSY.SL2Finite.SA,SbarVec,vec4,d_T4,src,δ,cut000]
lemma qvecSB (N:ℕ):SbarVec (oldSB N)=vec4 0 1 0 0+vec4 0 0 0 1:=by
 funext q;rcases q with ⟨m,p⟩;fin_cases m <;>
  norm_num [AdS5CFT4.SUSY.SL2Finite.SB,SbarVec,vec4,d_T4,src,δ,cut100,cut001] <;>try abel
lemma qvecSC (N:ℕ):SbarVec (oldSC N)=(2:ℂ) • vec4 0 0 1 0:=by
 funext q;rcases q with ⟨m,p⟩;fin_cases m <;>
  norm_num [AdS5CFT4.SUSY.SL2Finite.SC,SbarVec,vec4,d_T4,src,δ,cut010] <;>module
lemma qvecDA (N:ℕ):SbarVec (oldDA N)=vec22 1 0 0 0:=by
 funext q;rcases q with ⟨m,p⟩;fin_cases m <;>
  norm_num [AdS5CFT4.SUSY.SL2Finite.DA,SbarVec,vec22,T22,pderiv_mul,d_T2,src,δ,cut0,cut00] <;>ring
lemma qvecDB (N:ℕ):SbarVec (oldDB N)=(2:ℂ) • vec22 0 1 0 0:=by
 funext q;rcases q with ⟨m,p⟩;fin_cases m <;>
  norm_num [AdS5CFT4.SUSY.SL2Finite.DB,SbarVec,vec22,T22,pderiv_mul,d_T2,src,δ,cut1r,cut00,MvPolynomial.smul_eq_C_mul,map_ofNat] <;>ring
lemma qvecDC (N:ℕ):SbarVec (oldDC N)=(2:ℂ) • vec22 0 0 0 1:=by
 funext q;rcases q with ⟨m,p⟩;fin_cases m <;>
  norm_num [AdS5CFT4.SUSY.SL2Finite.DC,SbarVec,vec22,T22,pderiv_mul,d_T2,src,δ,cut0,cut01,cut10,MvPolynomial.smul_eq_C_mul,map_ofNat] <;>ring
theorem Q_SA(N:ℕ):Qpoly (oldSA N)=SA N:=by
 rw [Qpoly,qvecSA,book_vec4];rfl
theorem Q_SB(N:ℕ):Qpoly (oldSB N)=SB N+SD N:=by
 rw [Qpoly,qvecSB,book_add,book_vec4,book_vec4];rfl
theorem Q_SC(N:ℕ):Qpoly (oldSC N)=(2:ℂ) • SC N:=by
 rw [Qpoly,qvecSC,book_smul,book_vec4];rfl
theorem Q_DA(N:ℕ):Qpoly (oldDA N)=DE N:=by
 rw [Qpoly,qvecDA,book_vec22];rfl
theorem Q_DB(N:ℕ):Qpoly (oldDB N)=(2:ℂ) • DF N:=by
 rw [Qpoly,qvecDB,book_smul,book_vec22];rfl
theorem Q_DC(N:ℕ):Qpoly (oldDC N)=(2:ℂ) • DG N:=by
 rw [Qpoly,qvecDC,book_smul,book_vec22];rfl
#print axioms Q_SA
#print axioms Q_SB
#print axioms Q_SC
#print axioms Q_DA
#print axioms Q_DB
#print axioms Q_DC
end AdS5CFT4.SUSY.SL21Finite
