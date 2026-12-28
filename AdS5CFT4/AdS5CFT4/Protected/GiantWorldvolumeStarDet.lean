import AdS5CFT4.Protected.GiantWorldvolumeDetJet

/-! The actual determinant jet when the background Lorentz frame is
isotropic, the spatial first variation is diagonal, and the
first time-space variation is symmetric. ALL second coefficients
are arbitrary (spatial K, time-space n,n'), not put to zero before
the determinant calculation. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Matrix

def starData(S t1 t2 s1:ℝ)(m n n':Fin 3→ℝ)(K:Fin 3→Fin 3→ℝ):Fin 4→Fin 4→Data:=
 !![⟨-S,t1,t2⟩,⟨0,m 0,n 0⟩,⟨0,m 1,n 1⟩,⟨0,m 2,n 2⟩;
    ⟨0,m 0,n' 0⟩,⟨S,s1,K 0 0⟩,⟨0,0,K 0 1⟩,⟨0,0,K 0 2⟩;
    ⟨0,m 1,n' 1⟩,⟨0,0,K 1 0⟩,⟨S,s1,K 1 1⟩,⟨0,0,K 1 2⟩;
    ⟨0,m 2,n' 2⟩,⟨0,0,K 2 0⟩,⟨0,0,K 2 1⟩,⟨S,s1,K 2 2⟩]

def negativeStarDet(S t1 t2 s1:ℝ)(m:Fin 3→ℝ)(K:Fin 3→Fin 3→ℝ):Data:=
 ⟨S^4,S^3*(3*s1-t1),
 S^3*(K 0 0+K 1 1+K 2 2-t2)+3*S^2*s1^2-3*S^2*s1*t1+S^2*(m 0^2+m 1^2+m 2^2)⟩

lemma minor_succAbove_read(j:Fin 4)(k:Fin 3):j.succAbove k=if k.castSucc<j then k.castSucc else k.succ:=by
 fin_cases j <;>fin_cases k <;>decide

theorem actual_star_det(S t1 t2 s1:ℝ)(m n n':Fin 3→ℝ)(K:Fin 3→Fin 3→ℝ):
 jneg (det4Data (starData S t1 t2 s1 m n n' K))=negativeStarDet S t1 t2 s1 m K:=by
 unfold det4Data minorData det3Data starData negativeStarDet jthree jmul jadd jsub jneg
 simp only [minor_succAbove_read]
 norm_num [Fin.succ,Fin.castSucc,Matrix.of_apply,jmul,jadd,jsub,jneg] <;> congr 1 <;> ring_nf <;> simp

#print axioms actual_star_det
end AdS5CFT4.Protected.GiantFluct
