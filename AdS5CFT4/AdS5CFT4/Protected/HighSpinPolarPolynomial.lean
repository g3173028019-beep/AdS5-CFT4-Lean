import AdS5CFT4.Protected.HighSpinLocalCurrent
import AdS5CFT4.Protected.HighSpinTraceQuotient

/-! The literal homogeneous polarization polynomial at each physical
spacetime point; its coefficients are evaluated actual smooth
Frechet jets. This yields actual symmetric-traceless representatives
by the independent Fischer theorem. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin
open AdS5CFT4.Gauge MvPolynomial Finset
open scoped BigOperators Classical
abbrev PF:=MvPolynomial D ℂ
def polyJet(x:Point):ℕ→F→PF
  | 0, f => C (evaluate x f)
  | k+1, f => ∑a:D,X a*polyJet x k (d a f)
lemma eval_polyJet(x:Point)(z:D→ℂ)(k:ℕ)(f:F):eval z (polyJet x k f)=evaluate x (jet z k f):=by
  induction k generalizing f with
  |zero=>rw [polyJet,jet_zero,eval_C]
  |succ k ih=>
    rw [polyJet,jet_succ,along_apply,map_sum,map_sum]
    simp only [map_mul,eval_X,ih,map_smul,smul_eq_mul,d_jet]
lemma polyJet_hom(x:Point)(k:ℕ)(f:F):(polyJet x k f).IsHomogeneous k:=by
  induction k generalizing f with
  |zero=>exact isHomogeneous_C _ _
  |succ k ih=>
    rw [polyJet];apply IsHomogeneous.sum;intro a ha
    simpa [Nat.add_comm] using (isHomogeneous_X ℂ a).mul (ih (d a f))
lemma polyJet_deriv(x:Point)(k:ℕ)(f:F)(a:D):pderiv a (polyJet x k f)=(k:ℂ) • polyJet x (k-1) (d a f):=by
  induction k generalizing f with
  |zero=>simp [polyJet,pderiv_C]
  |succ k ih=>
    rw [polyJet,map_sum]
    simp_rw [pderiv_mul,ih,sum_add_distrib]
    have E:(∑b:D,pderiv a (X b:PF)*polyJet x k (d b f))=polyJet x k (d a f):=by
      rw [sum_eq_single a]
      · simp
      · intro b hb h;simp [pderiv_X,Pi.single_apply,h]
      · simp
    rw [E]
    by_cases K:k=0
    · subst k;simp
    · have H:k-1+1=k:=Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr K)
      have G:(∑b:D,X b*((k:ℂ) • polyJet x (k-1) (d a (d b f))))=(k:ℂ) • polyJet x k (d a f):=by
        simp_rw [mul_smul_comm,←smul_sum,d_commute_apply a]
        rw [show polyJet x k (d a f)=∑b:D,X b*polyJet x (k-1) (d b (d a f)) by
          calc _=polyJet x (k-1+1) (d a f):=congrArg (fun n=>polyJet x n (d a f)) H.symm
               _=_:=rfl]
      rw [G]
      simp only [Nat.succ_sub_one,Nat.cast_succ,add_smul,one_smul]
      abel
def generatingPoly(x:Point)(s:ℕ)(f g:F):PF:=∑k ∈ range (s+1),coef s k • (polyJet x k f*polyJet x (s-k) g)
lemma generating_hom(x:Point)(s:ℕ)(f g:F):(generatingPoly x s f g).IsHomogeneous s:=by
  unfold generatingPoly;apply IsHomogeneous.sum;intro k hk
  have H:k+(s-k)=s:=Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  simpa only [H] using (((polyJet_hom x k f).mul (polyJet_hom x (s-k) g)).C_mul (coef s k))
lemma generating_eval(x:Point)(s:ℕ)(z:D→ℂ)(f g:F):eval z (generatingPoly x s f g)=evaluate x (current s z f g):=by
  unfold generatingPoly current product
  rw [map_sum,map_sum]
  apply sum_congr rfl;intro k hk
  have E(f g:F):evaluate x (f*g)=evaluate x f*evaluate x g:=rfl
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,eval_C,map_mul,eval_polyJet,eval_polyJet,map_smul,E]
  rfl
#print axioms eval_polyJet
#print axioms polyJet_deriv
#print axioms generating_hom
#print axioms generating_eval
end AdS5CFT4.Protected.HighSpin
