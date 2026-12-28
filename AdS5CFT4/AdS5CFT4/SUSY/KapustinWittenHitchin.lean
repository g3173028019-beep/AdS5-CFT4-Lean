import AdS5CFT4.SUSY.KapustinWittenFields

/-! Exact local pullback of the original twisted equations to the
oriented 01 plane, corresponding to KW Eq.(4.1) on a product chart.
The other two components vanish and derivatives along the spectator
plane vanish. This is not a global moduli-space correspondence nor
the sigma-model approximation at finite compactification size. -/
noncomputable section
namespace AdS5CFT4.SUSY.KapustinWitten
open AdS5CFT4.Gauge
variable {N:ℕ}
def pulled (A Φ:One N):Prop:=
 ∀ i:Ix,(2 : ℕ) ≤ Fin.val i → A i=0 ∧ Φ i=0 ∧
  (∀j:Ix,entryD continuum i (A j)=0 ∧ entryD continuum i (Φ j)=0)
def Hitchin (A Φ:One N):Prop:=
 realCurv A Φ 0 1=0 ∧ mixedCurv A Φ 0 1=0 ∧
 (cov continuum A 0 (Φ 0)+cov continuum A 1 (Φ 1))=0

lemma plane_faithful {V:Type*}[AddCommGroup V](B:Ix→Ix→V)
 (skew:∀i j,B j i= -B i j)(diag:∀i,B i i=0)
 (outer:∀i j,(2 : ℕ) ≤ Fin.val i→B i j=0)(h:B 0 1=0):∀i j,B i j=0:=by
 intro i j
 by_cases hi:2≤(Fin.val i : ℕ)
 · exact outer i j hi
 by_cases hj:2≤(Fin.val j : ℕ)
 · exact (skew j i).trans (neg_eq_zero.mpr (outer j i hj))
 have vi:(i:ℕ)=0∨(i:ℕ)=1:=by omega
 have vj:(j:ℕ)=0∨(j:ℕ)=1:=by omega
 have ii:i=0∨i=1:=vi.imp (fun h=>Fin.ext h) (fun h=>Fin.ext h)
 have jj:j=0∨j=1:=vj.imp (fun h=>Fin.ext h) (fun h=>Fin.ext h)
 rcases ii with rfl|rfl <;>rcases jj with rfl|rfl
 · exact diag _
 · exact h
 · rw [skew 0 1,h,neg_zero]
 · exact diag _

lemma X_plane_skew (A Φ:One N)(i j:Ix):realCurv A Φ j i= -realCurv A Φ i j:=by
 unfold realCurv curv bracket
 abel
lemma Y_plane_skew (A Φ:One N)(i j:Ix):mixedCurv A Φ j i= -mixedCurv A Φ i j:=by
 unfold mixedCurv
 abel
lemma X_plane_diag (A Φ:One N)(i:Ix):realCurv A Φ i i=0:=by
 simp [realCurv,bracket]
lemma Y_plane_diag (A Φ:One N)(i:Ix):mixedCurv A Φ i i=0:=by
 simp [mixedCurv]
lemma X_plane_outer (A Φ:One N)(h:pulled A Φ)(i j:Ix)(hi:(2 : ℕ) ≤ Fin.val i):
 realCurv A Φ i j=0:=by
 rcases h i hi with ⟨ha,hφ,hd⟩
 simp [realCurv,curv,ha,hφ,bracket,(hd j).1]
lemma Y_plane_outer (A Φ:One N)(h:pulled A Φ)(i j:Ix)(hi:(2 : ℕ) ≤ Fin.val i):
 mixedCurv A Φ i j=0:=by
 rcases h i hi with ⟨ha,hφ,hd⟩
 simp [mixedCurv,cov,ha,hφ,bracket,(hd j).2]

lemma reduced_moment (A Φ:One N)(h:pulled A Φ):
 moment A Φ= -(cov continuum A 0 (Φ 0)+cov continuum A 1 (Φ 1)):=by
 have H2:Φ 2=0:=(h 2 (by decide)).2.1
 have H3:Φ 3=0:=(h 3 (by decide)).2.1
 have S2:cov continuum A 2 (Φ 2)=0:=by simp [H2,cov,bracket]
 have S3:cov continuum A 3 (Φ 3)=0:=by simp [H3,cov,bracket]
 unfold moment
 change -(cov continuum A 0 (Φ 0)+
  (cov continuum A 1 (Φ 1)+(cov continuum A 2 (Φ 2)+
   (cov continuum A 3 (Φ 3)+0))))=_
 rw [S2,S3]
 simp

theorem selected_hitchin (A Φ:One N)(h:pulled A Φ)(hA:compact A)(hΦ:compact Φ):
 equation Complex.I A Φ↔Hitchin A Φ:=by
 rw [complexified_real_system A Φ hA hΦ,reduced_moment A Φ h,neg_eq_zero]
 unfold Hitchin
 constructor
 · rintro ⟨H,m⟩
   exact ⟨(H 0 1).1,(H 0 1).2,m⟩
 · rintro ⟨X,Y,m⟩
   exact ⟨fun i j=>⟨plane_faithful _ (X_plane_skew A Φ) (X_plane_diag A Φ)
     (X_plane_outer A Φ h) X i j,plane_faithful _ (Y_plane_skew A Φ)
     (Y_plane_diag A Φ) (Y_plane_outer A Φ h) Y i j⟩,m⟩

theorem every_twist_hitchin (A Φ:One N)(h:pulled A Φ)(hA:compact A)(hΦ:compact Φ):
 (∀t:ℂ,t≠0→equation t A Φ)↔Hitchin A Φ:=by
 constructor
 · intro H
   exact (selected_hitchin A Φ h hA hΦ).mp (H Complex.I Complex.I_ne_zero)
 · intro H t ht
   obtain ⟨xy,m⟩:=(complexified_real_system A Φ hA hΦ).mp
     ((selected_hitchin A Φ h hA hΦ).mpr H)
   have X:slots (realCurv A Φ)=0:=funext fun _=>(xy _ _).1
   have Y:slots (mixedCurv A Φ)=0:=funext fun _=>(xy _ _).2
   simp [equation,KW,X,Y,m,selfDual,antiDual,star2]
#print axioms selected_hitchin
#print axioms every_twist_hitchin
end AdS5CFT4.SUSY.KapustinWitten
