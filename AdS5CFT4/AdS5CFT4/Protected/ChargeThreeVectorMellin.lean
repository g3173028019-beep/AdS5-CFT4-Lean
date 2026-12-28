import AdS5CFT4.Protected.ChargeThreeVectorVertex
import AdS5CFT4.Protected.ChargeThreeBFMellin
import AdS5CFT4.Protected.MixedEqualPairSpinMellin

/-! Genuine new equal-pair vector real Mellin amplitude. The two ab
Gamma raises of the first marked contact integral are different from
the one raise of the second. Both are retained, and the primary spin-one
pole is read out only from the common positive real strip. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector
open Real MeasureTheory Set Filter Mellin Finset
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33BF (base1 base_rise first_slot fourStrip)
open AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead
open scoped Topology

def b2(q:Pair33BF.Strip):RealStrip:=Pair33Four.base (fourStrip q)
def x(q:Pair33BF.Strip):ℝ:=(q.p+3-q.T)/2
def y(q:Pair33BF.Strip):ℝ:=(q.p+3-q.U)/2
def d1(q:Pair33BF.Strip):ℝ:=(2-q.S)/2
def d2(q:Pair33BF.Strip):ℝ:=(4-q.S)/2
lemma b2_slots(q:Pair33BF.Strip):delta (b2 q) .ab=d2 q ∧ delta (b2 q) .ac=x q ∧ delta (b2 q) .ae=y q ∧ delta (b2 q) .bc=y q ∧ delta (b2 q) .be=x q ∧ delta (b2 q) .ce=(2*q.p-q.S)/2:=Pair33Four.physical_slots (fourStrip q)
lemma b1_slots(q:Pair33BF.Strip):delta (base1 q) .ab=d1 q ∧ delta (base1 q) .ac=x q ∧ delta (base1 q) .ae=y q ∧ delta (base1 q) .bc=y q ∧ delta (base1 q) .be=x q:=by
 have A:=b2_slots q
 have E(i:Edge):delta (b2 q) i=delta (base1 q) i+Edge.mark .ab i:=by rw [b2,←base_rise,exact_marked_slot]
 have H:=E .ac;have J:=E .ae;have K:=E .bc;have L:=E .be
 simp only [Edge.mark,if_neg (by decide:Edge.ab≠Edge.ac),if_neg (by decide:Edge.ab≠Edge.ae),if_neg (by decide:Edge.ab≠Edge.bc),if_neg (by decide:Edge.ab≠Edge.be),add_zero] at H J K L
 exact ⟨first_slot q,H.symm.trans A.2.1,J.symm.trans A.2.2.1,K.symm.trans A.2.2.2.1,L.symm.trans A.2.2.2.2.1⟩

lemma coeff1{p:ℝ}(hp:3≤p):coeff 2 1 (p+1) p=C0 p/p:=(Pair22.coeff_simple (show 2≤p by linarith)).1
lemma coeff2{p:ℝ}(hp:3≤p):coeff 3 2 (p+1) p=C0 p/2:=by
 unfold coeff C0
 rw [show (3+2+(p+1)+p-4)/2=p+1 by ring]
 simp only [gamma2,gamma3]
 have P:=Gamma_pos_of_pos (show 0<p by linarith)
 have Q:=Gamma_pos_of_pos (show 0<p+1 by linarith)
 field_simp [P.ne',Q.ne'] <;>ring

lemma all1(q:Pair33BF.Strip):mellinConstant (raised (base1 q).w .ac)=C0 q.p/q.p ∧
 mellinConstant (raised (base1 q).w .ae)=C0 q.p/q.p ∧ mellinConstant (raised (base1 q).w .bc)=C0 q.p/q.p ∧ mellinConstant (raised (base1 q).w .be)=C0 q.p/q.p:=by
 have A:=coeff1 q.hp
 have E:=Pair22.perm_last 2 1 (q.p+1) q.p
 have F:=Pair22.perm_coeff 2 1 (q.p+1) q.p
 have G:=Pair22.perm_coeff 2 1 q.p (q.p+1)
 simp only [Mixed.coeff_matches]
 unfold base1 Pair33BF.lower1 Pair22.lowered raised Edge.incA Edge.incB Edge.incC Edge.incE
 norm_num
 exact ⟨A,E.symm.trans A,G.symm.trans (E.symm.trans A),F.symm.trans A⟩
lemma all2(q:Pair33BF.Strip):mellinConstant (raised (b2 q).w .ac)=C0 q.p/2 ∧
 mellinConstant (raised (b2 q).w .ae)=C0 q.p/2 ∧ mellinConstant (raised (b2 q).w .bc)=C0 q.p/2 ∧ mellinConstant (raised (b2 q).w .be)=C0 q.p/2:=by
 have A:=coeff2 q.hp
 have E:=Pair22.perm_last 3 2 (q.p+1) q.p
 have F:=Pair22.perm_coeff 3 2 (q.p+1) q.p
 have G:=Pair22.perm_coeff 3 2 q.p (q.p+1)
 simp only [Mixed.coeff_matches]
 unfold b2 Pair33Four.base fourStrip Pair33Four.lowered raised Edge.incA Edge.incB Edge.incC Edge.incE
 norm_num
 exact ⟨A,E.symm.trans A,G.symm.trans (E.symm.trans A),F.symm.trans A⟩

def rel1(q:Pair33BF.Strip):ℝ:= -C0 q.p*(x q-y q)/(2*d1 q*d2 q)
def rel2(q:Pair33BF.Strip):ℝ:= -q.p*C0 q.p*(x q-y q)/(4*d2 q)
lemma first_rel(n:ℕ)(q:Pair33BF.Strip)(hp:q.p=p n):
 (terms n).relative (base1 q)=rel1 q*d2 q:=by
 obtain ⟨AB,AC,AE,BC,BE⟩:=b1_slots q
 obtain ⟨H,J,K,L⟩:=all1 q
 unfold Pair22.Combination.relative terms
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Pair22.Term.relative]
 rw [Mixed.actual_rel_single,Mixed.actual_rel_single,Mixed.actual_rel_single,Mixed.actual_rel_single,H,J,K,L,AB,AC,AE,BC,BE,←hp]
 unfold rel1 d1 d2
 field_simp [show q.p≠0 by linarith [q.hp],show 2-q.S≠0 by linarith [q.hs],show 4-q.S≠0 by linarith [q.hs]] <;>ring
lemma second_rel(n:ℕ)(q:Pair33BF.Strip)(hp:q.p=p n):
 (terms n).relative (b2 q)=rel2 q:=by
 obtain ⟨AB,AC,AE,BC,BE,CE⟩:=b2_slots q
 obtain ⟨H,J,K,L⟩:=all2 q
 unfold Pair22.Combination.relative terms
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,Pair22.Term.relative]
 rw [Mixed.actual_rel_single,Mixed.actual_rel_single,Mixed.actual_rel_single,Mixed.actual_rel_single,H,J,K,L,AB,AC,AE,BC,BE,←hp]
 unfold rel2 d2;field_simp [show 4-q.S≠0 by linarith [q.hs]] <;>ring

def shape(n:ℕ)(q:Pair33BF.Strip)(U V:ℝ):ℝ:=(terms n).shapes (base1 q).w U V+(terms n).shapes (b2 q).w U V

def amplitude(p S T U:ℝ):ℝ:=C0 p*(T-U)/((2-S)*(4-S))+p*C0 p*(T-U)/(4*(4-S))
lemma relative_read(q:Pair33BF.Strip):rel1 q+rel2 q=amplitude q.p q.S q.T q.U:=by
 unfold rel1 rel2 amplitude x y d1 d2
 field_simp [show 2-q.S≠0 by linarith [q.hs],show 4-q.S≠0 by linarith [q.hs]] <;>ring

theorem actual_transform(n:ℕ)(q:Pair33BF.Strip)(hp:q.p=p n):
 Integrable (Mixed.weighted (base1 q) (shape n q)) pairs ∧
 (∫uv,Mixed.weighted (base1 q) (shape n q) uv ∂pairs)=gammaSix (rise (b2 q) .ab)*amplitude q.p q.S q.T q.U:=by
 have L1:=(terms n).transform_sum (base1 q)
 have L2:=(terms n).transform_sum (b2 q)
 have E(uv:Pair):Mixed.weighted (base1 q) (shape n q) uv=
 Mixed.weighted (base1 q) ((terms n).shapes (base1 q).w) uv+Mixed.weighted (b2 q) ((terms n).shapes (b2 q).w) uv:=by
  unfold Mixed.weighted shape b2 Pair33Four.base fourStrip base1;dsimp only;ring
 refine ⟨(L1.1.add L2.1).congr (Eventually.of_forall fun uv=>(E uv).symm),?_⟩
 simp_rw [E];rw [integral_add L1.1 L2.1,L1.2,L2.2,first_rel n q hp,second_rel n q hp,base_rise,←show b2 q=Pair33Four.base (fourStrip q) by rfl,actual_gamma_raised (b2 q) .ab,(b2_slots q).1,←relative_read]
 ring

def alongT(p S T:ℝ):ℝ:=amplitude p S T (6+2*p-S-T)

theorem actual_primary_residue(p T:ℝ):Tendsto (fun S:ℝ=>(2-S)*alongT p S T) (𝓝[<] 2)
 (𝓝 (C0 p*(T-p-2))) :=by
 let f:=fun S:ℝ=>C0 p*(2*T+S-6-2*p)/(4-S)+(2-S)*p*C0 p*(2*T+S-6-2*p)/(4*(4-S))
 have H:ContinuousAt f 2:=by unfold f;fun_prop (disch:=norm_num)
 have V:f 2=C0 p*(T-p-2):=by unfold f;norm_num <;>ring
 rw [←V];apply (H.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with S hS
 change S<2 at hS;unfold f alongT amplitude
 field_simp [show 2-S≠0 by linarith,show 4-S≠0 by linarith];ring

#print axioms actual_transform
#print axioms actual_primary_residue
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector
