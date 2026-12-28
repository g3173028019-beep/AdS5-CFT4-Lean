import AdS5CFT4.Moduli.D3ClusterProbeNonPair

/-! Literal full warp minus all actual isolated-source DBI probes is
not pair additive at order six, even after flat DBI subtraction. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Finset Filter Set Real
open scoped Topology BigOperators

def oneMag {K:ℕ}(gs α:ℝ)(m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(i:Fin K):ℝ→ℝ:=
    probeMagDiff gs α (fun _:Fin 1=>m i) (fun _=>v i) p
def oneVel {K:ℕ}(gs α:ℝ)(m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(i:Fin K):ℝ→ℝ:=
    probeVelDiff gs α (fun _:Fin 1=>m i) (fun _=>v i) p

theorem one_source_sum {K:ℕ}(m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(i:Fin K):
    sourceSum (fun _:Fin 1=>m i) (fun _=>v i) p=stackResidue m v p i:=by
  simp [sourceSum,stackResidue]

private theorem sum_lim {ι:Type*}(S:Finset ι)(f:ι→ℝ→ℝ)(c:ι→ℝ)
    (h:∀i∈S,Tendsto (f i) (𝓝[≠](0:ℝ)) (𝓝 (c i))):
    Tendsto (fun t=>∑i∈S,f i t) (𝓝[≠]0) (𝓝 (∑i∈S,c i)):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert i S hi ih=>
    simp only [sum_insert hi]
    simpa using (h i (mem_insert_self _ _)).add (ih fun j hj=>h j (mem_insert_of_mem hj))

theorem fourth_cancel {K:ℕ}(w:Fin K→ℝ)(A:ℝ)(F:Fin K→ℝ)(b:ℝ):
    (A-coeff4 (∑i,w i)*b^4)/b^6-∑i,(F i-coeff4 (w i)*b^4)/b^6=
      (A-∑i,F i)/b^6:=by
  unfold coeff4
  rw [←sum_div,sum_sub_distrib,←sum_mul,←sum_div]
  ring

theorem actual_non_pair_limits {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i):
    Tendsto (fun b=>(probeMagDiff gs α m v p b-∑i,oneMag gs α m v p i b)/b^6)
      (𝓝[≠]0) (𝓝 (-gs*crossResidue (stackResidue m v p)/(32*π^3))) ∧
    Tendsto (fun b=>(probeVelDiff gs α m v p b-∑i,oneVel gs α m v p i b)/b^6)
      (𝓝[≠]0) (𝓝 (gs*crossResidue (stackResidue m v p)/(32*π^3))):=by
  let w:=stackResidue m v p
  have h:=actual_many_centre_sextic gp ap m v p reg
  have h1 (i:Fin K):=
    actual_many_centre_sextic gp ap (fun _:Fin 1=>m i) (fun _=>v i) p (fun _=>reg i)
  have A:=sum_lim (univ:Finset (Fin K)) (fun i b=>(oneMag gs α m v p i b-coeff4 (w i)*b^4)/b^6)
    (fun i=> -coeff6 gs α (w i)) (fun i _=>by
      simpa only [oneMag,w,one_source_sum] using (h1 i).1)
  have B:=sum_lim (univ:Finset (Fin K)) (fun i b=>(oneVel gs α m v p i b-coeff4 (w i)*b^4)/b^6)
    (fun i=>coeff6 gs α (w i)) (fun i _=>by
      simpa only [oneVel,w,one_source_sum] using (h1 i).2)
  have D:=true_non_pair_coeff gs α w
  change Tendsto _ _ (𝓝 (-gs*crossResidue w/(32*π^3))) ∧ Tendsto _ _ (𝓝 (gs*crossResidue w/(32*π^3)))
  constructor
  · have L:=h.1.sub A
    have C:-coeff6 gs α (sourceSum m v p)-(∑i,-coeff6 gs α (w i))=
        -gs*crossResidue w/(32*π^3):=by
      rw [sum_neg_distrib]
      change -coeff6 gs α (∑i,w i)-(-∑i,coeff6 gs α (w i))=_
      linear_combination -D
    rw [C] at L
    apply L.congr
    intro b
    exact fourth_cancel w _ _ _
  · have L:=h.2.sub B
    change Tendsto _ _ (𝓝 (coeff6 gs α (∑i,w i)-∑i,coeff6 gs α (w i))) at L
    rw [D] at L
    apply L.congr
    intro b
    exact fourth_cancel w _ _ _

#print axioms actual_non_pair_limits
end AdS5CFT4.Moduli.Multi
