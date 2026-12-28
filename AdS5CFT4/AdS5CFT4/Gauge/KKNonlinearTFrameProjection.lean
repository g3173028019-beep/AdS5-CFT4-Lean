import AdS5CFT4.Gauge.KKNonlinearTProjection
/-! A genuine complete orthogonal frame with first coordinate Y
supplies exactly the rectangular tangent-frame identities used
by the Schur complement. This proof is generic in dimension. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators Matrix
theorem actual_frame_projection{n:ℕ}(O:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h:Oᵀ*O=1):
    let y:Fin (n+1)→ℝ:=fun i=>O i 0
    let V:Matrix (Fin (n+1)) (Fin n) ℝ:=fun i j=>O i j.succ
    Vᵀ*V=1 ∧ V*Vᵀ=1-vecMulVec y y ∧ Vᵀ*ᵥy=0:=by
  dsimp
  have hh:O*Oᵀ=1:=mul_eq_one_comm.mp h
  refine ⟨?_,?_,?_⟩
  · ext i j
    have E:=congrFun (congrFun h i.succ) j.succ
    change (∑k:Fin (n+1),O k i.succ*O k j.succ)=(1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i.succ j.succ at E
    change (∑k:Fin (n+1),O k i.succ*O k j.succ)=_
    rw [E]
    simp [Matrix.one_apply]
  · ext i j
    have E:=congrFun (congrFun hh i) j
    change (∑k:Fin (n+1),O i k*O j k)=(1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i j at E
    rw [Fin.sum_univ_succ] at E
    change (∑k:Fin n,O i k.succ*O j k.succ)=(1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i j-O i 0*O j 0
    linarith [E]
  · funext i
    have E:=congrFun (congrFun h i.succ) (0:Fin (n+1))
    change (∑k:Fin (n+1),O k i.succ*O k 0)=(1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i.succ 0 at E
    change (∑k:Fin (n+1),O k i.succ*O k 0)=0
    rw [E]
    simp [Matrix.one_apply,Fin.succ_ne_zero]
#print axioms actual_frame_projection
end AdS5CFT4.Gauge.KKNonAbelian
