import AdS5CFT4.Protected.SPOYoungZeroStability
import AdS5CFT4.Protected.SingleParticleRiesz
import AdS4CFT3.D4FluxActualSchurGrading

/-! Removing a zero eigenvalue from the actual root probe. In the
fixed-charge sector J<N every allowed Young profile has a leading
zero row. The measured Schur evaluation at root-of-unity plus
coincident zeros really reduces to the J-rank regular problem. -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact
open Matrix MvPolynomial Finset
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSchurQuotient (schur)
open AdS4CFT3.D4FluxActualSchurGrading (schur_permutation)
open AdS5CFT4.Protected.SingleParticle (value eigen probeMatrix)
open AdS5CFT4.Moduli.LLM.Edge (field actual_state)
open scoped Classical

def tailYoung {n:ℕ}(m:GNO (n+1)):GNO n:=
 ⟨fun i=>m.val i.succ,fun i j h=>m.property (Fin.succ_le_succ_iff.mpr h)⟩

lemma leading_zero{n:ℕ}(m:GNO (n+1))(h:boxes m≤n):m.val 0=0:=by
 by_contra H
 have L(i:Fin (n+1)):1≤m.val i:=le_trans (Nat.pos_of_ne_zero H) (m.property (Fin.zero_le _))
 have B:(∑i:Fin (n+1),1)≤boxes m:=Finset.sum_le_sum (fun i _=>L i)
 simp at B
 omega

lemma tail_boxes{n:ℕ}(m:GNO (n+1))(h:boxes m≤n):
 boxes (tailYoung m)=boxes m:=by
 unfold boxes
 rw [Fin.sum_univ_succ,leading_zero m h,zero_add]
 rfl

lemma tail_fill{n:ℕ}(m:GNO (n+1)):
 tailProfile (fill m).val=(fill (tailYoung m)).val:=by
 funext i
 change m.val i.succ+(i.val+1)-1=m.val i.succ+i.val
 omega

lemma rotate_eigen{n J:ℕ}(h:J≤n):
 (Fin.cases 0 (eigen n J)) ∘ finRotate (n+1)=eigen (n+1) J:=by
 funext i
 by_cases H:i.val<n
 · rw [Function.comp_apply,finRotate_of_lt H]
   change (Fin.cases (motive:=fun _=>ℂ) 0 (eigen n J)) (Fin.succ ⟨i.val,H⟩)=eigen (n+1) J i
   simp [eigen]
 · have E:i=Fin.last n:=Fin.ext (by simp only [Fin.val_last];have L:=i.isLt;omega)
   rw [E,Function.comp_apply,finRotate_last]
   simpa [eigen,not_lt_of_ge h]

theorem actual_probe_tail{n J:ℕ}(h:J≤n)(m:GNO (n+1))(hm:boxes m=J):
 value (n+1) J (field m)=value n J (field (tailYoung m)):=by
 have h0:(fill m).val 0=0:=by simpa [fill] using leading_zero m (hm ▸ h)
 simp only [value,probeMatrix,actual_state]
 rw [←rotate_eigen h,←eval_rename,schur_permutation,eval_drop0,
   actual_zero_stability _ (fill m).property h0,tail_fill]

#print axioms actual_probe_tail
end AdS5CFT4.Protected.SPOExact
