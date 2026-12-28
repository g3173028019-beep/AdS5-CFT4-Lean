import AdS5CFT4.SUSY.PPWaveKSENullProjector
import AdS5CFT4.SUSY.DInstantonEuclideanSlash
/-! Reuse the earlier true positive-Euclidean Clifford slash
invertibility only on the physical eight transverse spacelike
axes of this Lorentzian wave. Time and circle coordinates are
zero. The reflected first transverse coefficient is retained. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators
def trSlash(a:Trans→ℝ):M32:=∑i,(a i:ℂ) • Tr i
def embedded(a:Trans→ℝ):I10→ℝ:=Sum.elim
 ![0,-a (Sum.inl 0),a (Sum.inl 1),a (Sum.inl 2),a (Sum.inl 3)]
 ![a (Sum.inr 0),a (Sum.inr 1),a (Sum.inr 2),a (Sum.inr 3),0]
lemma embedded_read(a:Trans→ℝ)(i:Trans):embedded a (tid i)=if i=Sum.inl 0 then -a i else a i:=by
 rcases i with i|i <;>fin_cases i <;>rfl
lemma embedded_nonzero(a:Trans→ℝ)(h:a≠0):embedded a≠0:=by
 intro E
 apply h
 funext i
 have H:=congrFun E (tid i)
 rw [embedded_read] at H
 split_ifs at H <;>simpa using H
lemma embedded_slash(a:Trans→ℝ):EuInstanton.slash (embedded a)=trSlash a:=by
 unfold EuInstanton.slash trSlash
 rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
 simp [embedded,EuInstanton.EΓ,Tr,trSign,tid,aid,sid,Fin.sum_univ_succ,smul_smul]
theorem trSlash_injective(a:Trans→ℝ)(h:a≠0):Function.Injective (fun v:V32=>trSlash a*ᵥ v):=by
 intro v w E
 change trSlash a*ᵥ v=trSlash a*ᵥ w at E
 have H:EuInstanton.slash (embedded a)*ᵥ(v-w)=0:=by rw [embedded_slash,Matrix.mulVec_sub,E,sub_self]
 exact sub_eq_zero.mp ((EuInstanton.slash_kernel _ (embedded_nonzero a h) _).mp H)
lemma plus_slash(a:Trans→ℝ):Lplus*trSlash a= -(trSlash a*Lplus):=by
 unfold trSlash
 simp_rw [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,plus_tr,smul_neg,Finset.sum_neg_distrib]
theorem nonzero_curv_row(a:Trans→ℝ)(h:a≠0)(v:V32):
 (Lplus*trSlash a)*ᵥ v=0↔Lplus*ᵥ v=0:=by
 rw [plus_slash,Matrix.neg_mulVec,neg_eq_zero,←Matrix.mulVec_mulVec]
 constructor
 · intro H
   exact trSlash_injective a h (H.trans (Matrix.mulVec_zero _).symm)
 · intro H;rw [H,Matrix.mulVec_zero]
#print axioms embedded_slash
#print axioms trSlash_injective
#print axioms nonzero_curv_row
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
