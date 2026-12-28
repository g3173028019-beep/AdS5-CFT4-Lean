import AdS5CFT4.Protected.SO6OddQuarticFlavorJoin
noncomputable section
namespace AdS5CFT4.Protected.OddQuartic.Transition
open Finset MvPolynomial Matrix AdS5CFT4.Protected.TwentyKSource AdS5CFT4.Protected.OddQuartic AdS5CFT4.Protected.OddQuartic.Physical
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right inner_add_left inner_add_right inner_sub_left inner_sub_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL)
open scoped Classical ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]{n:ℕ}
def label(i:Fin 4):F:=⟨i.val+2,by omega⟩
lemma label_inj:Function.Injective label:=by intro a b h;apply Fin.ext;have E:=congrArg Fin.val h;dsimp [label] at E;omega
lemma label_ne0(i:Fin 4):label i≠0:=by intro h;have E:=congrArg Fin.val h;change i.val+2=0 at E;omega
lemma label_ne1(i:Fin 4):label i≠1:=by intro h;have E:=congrArg Fin.val h;change i.val+2=1 at E;omega
def w(e:ι→M n)(i:Fin 4):VPoly ι:=state e (label i) 0 1
def u(e:ι→M n):VPoly ι:=∑i:Fin 4,w e i
def v(e:ι→M n):VPoly ι:=w e 0-w e 1
def b(e:ι→M n):VPoly ι:=w e 0+w e 1
def L:VPoly ι:=H (label 0) (label 1)
def cn(n:ℕ):ℂ:=2*D n*(D n-3)
lemma U_source(e:ι→M n):frame e AdS5CFT4.Protected.SixSinglet.oddPacket=u e:=by
 unfold AdS5CFT4.Protected.SixSinglet.oddPacket u;rw [Fin.sum_univ_four];simp [frame_state,w,label]
lemma V_source(e:ι→M n):frame e (AdS5CFT4.Protected.SixSinglet.oddWord 2 0 1-AdS5CFT4.Protected.SixSinglet.oddWord 3 0 1)=v e:=by simp [v,w,label,frame_state]
lemma grade_w(e:ι→M n)(i j:Fin 4):fEuler (label i) (w e j)=if i=j then 2*w e j else 0:=by
 unfold w;rw [actual_flavor_degree e (label i) (label j) (label_ne0 i) (label_ne1 i)]
 simp [label_inj.eq_iff]
lemma grade_u(e:ι→M n)(i:Fin 4):fEuler (label i) (u e)=2*w e i:=by
 unfold u;rw [fEuler_sum];simp_rw [grade_w];simp
lemma join_u(e:ι→M n):grad (L:VPoly ι) (u e)=4*v e:=by
 rw [L,actual_light_join,grade_u,grade_u];unfold v;ring
lemma join_v(e:ι→M n):grad (L:VPoly ι) (v e)=4*b e:=by
 rw [L,actual_light_join];simp only [v,b,fEuler_sub,grade_w];norm_num <;>ring
lemma pair(e:ι→M n)(G:Frame e)(hn:(n:ℂ)≠0)(i j:Fin 4):Gaussian.inner (w e i) (w e j)=if i=j then cn n else 0:=by
 by_cases h:i=j
 · subst j;rw [if_pos rfl];exact actual_norm e G hn (label i) 0 1 (label_ne0 i) (label_ne1 i) (by decide)
 · rw [if_neg h];exact actual_orth e (label i) (label j) 0 1 (fun K=>h (label_inj K)) (label_ne0 i) (label_ne1 i)
lemma norm_u(e:ι→M n)(G:Frame e)(hn:(n:ℂ)≠0):Gaussian.inner (u e) (u e)=4*cn n:=by
 unfold u;simp_rw [inner_sum_left,inner_sum_right,pair e G hn];simp [nsmul_eq_mul]
lemma norm_v(e:ι→M n)(G:Frame e)(hn:(n:ℂ)≠0):Gaussian.inner (v e) (v e)=2*cn n:=by
 simp [v,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,pair e G hn];ring
lemma orth_vu(e:ι→M n)(G:Frame e)(hn:(n:ℂ)≠0):Gaussian.inner (v e) (u e)=0:=by
 unfold v u;rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left];simp_rw [inner_sum_right,pair e G hn];simp
lemma orth_bv(e:ι→M n)(G:Frame e)(hn:(n:ℂ)≠0):Gaussian.inner (b e) (v e)=0:=by
 simp [b,v,AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,pair e G hn]
lemma norm_L(e:ι→M n)(G:Frame e):Gaussian.inner (L:VPoly ι) L=4*D n:=by
 unfold L H
 simp [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,gram_diag,label,G.card];ring
lemma inner_four(P Q:VPoly ι):Gaussian.inner (4*P) Q=4*Gaussian.inner P Q:=by
 rw [show (4:VPoly ι)=C (4:ℂ) from (map_ofNat (C:ℂ→+*VPoly ι) 4).symm,inner_scalarL];rw [show conj (4:ℂ)=4 by exact map_ofNat (starRingEnd ℂ) 4]
/-- Original separated tree OPE one light line to each heavy endpoint. U and V
are the previously verified nonprotected 12N/8N eigenstates. -/
theorem actual_mixed_three(e:ι→M n)(G:Frame e)(hn:(n:ℂ)≠0):
 lightWick (label 0) (label 1) (u e) (v e)=8*cn n ∧
 lightWick (label 0) (label 1) (u e) (u e)=0 ∧ lightWick (label 0) (label 1) (v e) (v e)=0:=by
 simp only [actual_light_Wick,show H (label 0) (label 1)= (L:VPoly ι) from rfl,join_u,join_v,inner_four,norm_v e G hn,orth_vu e G hn,orth_bv e G hn]
 constructor
 · ring
 · simp
/-- Absolute squared unit-normalized transition coefficient; nonzero for N≥3. -/
theorem normalized_transition(e:ι→M n)(G:Frame e)(hN:3≤n):
 ((lightWick (label 0) (label 1) (u e) (v e)).re)^2/((Gaussian.inner (u e) (u e)).re*(Gaussian.inner (v e) (v e)).re*(Gaussian.inner (L:VPoly ι) L).re)=2/((n:ℝ)^2-1)∧0<(lightWick (label 0) (label 1) (u e) (v e)).re:=by
 have hn:(n:ℂ)≠0:=by exact_mod_cast (show n≠0 by omega)
 rw [(actual_mixed_three e G hn).1,norm_u e G hn,norm_v e G hn,norm_L e G]
 let d:ℝ:=(n:ℝ)^2-1
 have A:(3:ℝ)≤n:=by exact_mod_cast hN
 have B:3<d:=by dsimp [d];nlinarith
 have Dp:0<d:=by linarith
 have E:D n=(d:ℂ):=by unfold D;dsimp[d];push_cast;ring
 have Cn:cn n=((2*d*(d-3):ℝ):ℂ):=by unfold cn;rw [E];push_cast;ring
 rw [Cn,E]
 simp only [←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.ofReal_re]
 change (8*(2*d*(d-3)))^2/((4*(2*d*(d-3)))*(2*(2*d*(d-3)))*(4*d))=2/d∧0<8*(2*d*(d-3))
 constructor
 · field_simp [Dp.ne',ne_of_gt (sub_pos.mpr B)];ring
 · exact mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) Dp) (sub_pos.mpr B))
#print axioms U_source
#print axioms V_source
#print axioms actual_mixed_three
#print axioms normalized_transition
end AdS5CFT4.Protected.OddQuartic.Transition
