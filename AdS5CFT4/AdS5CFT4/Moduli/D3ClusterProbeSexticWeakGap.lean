import AdS5CFT4.Moduli.D3ClusterProbeNonPairLimit
import AdS5CFT4.Moduli.D3ClusterProbeOneLoop
import AdS5CFT4.Moduli.D3SchwingerOctic

/-! A genuine distinction of loop orders. The selected one-loop W
determinant still vanishes at magnetic sixth order with unequal masses.
The original multicentre probe does not. This isolates the term a
higher-loop field-theory calculation would have to account for; no
unverified two-loop identity is asserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Finset Filter Real
open scoped Topology BigOperators
open Schwinger

private theorem sum_zero_lim {ι:Type*}(S:Finset ι)(f:ι→ℝ→ℝ)
    (h:∀i∈S,Tendsto (f i) (𝓝[≠](0:ℝ)) (𝓝 0)):
    Tendsto (fun t=>∑i∈S,f i t) (𝓝[≠]0) (𝓝 0):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert i S hi ih=>
    simp only [sum_insert hi]
    simpa using (h i (mem_insert_self _ _)).add (ih fun j hj=>h j (mem_insert_of_mem hj))

theorem actual_many_mass_F6_vanish {K:ℕ}(m:Fin K→ℕ)(e:BlockColor m≃Fin (rankTotal m))
    (v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i):
    Tendsto (fun B=>(weakSplit m e v p B-coeff4 (sourceSum m v p)*B^4)/B^6)
      (𝓝[≠]0) (𝓝 0):=by
  have L:=sum_zero_lim (univ:Finset (Fin K))
    (fun i B=>(m i:ℝ)*((singleRoot (rootM p (v i)) B-
      B^4/(16*π^2*(rootM p (v i))^4))/B^6))
    (fun i _=>by simpa using (actual_F6_vanish (rootM_pos (reg i))).const_mul (m i:ℝ))
  apply L.congr
  intro B
  rw [weakSplit_sum]
  unfold coeff4 sourceSum
  rw [sum_div,sum_mul,←sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  unfold stackResidue
  ring

theorem actual_multimass_sextic_mismatch {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(e:BlockColor m≃Fin (rankTotal m))(v:Fin K→RealSix)(p:RealSix)
    (reg:∀i,p≠v i):
    Tendsto (fun B=>(probeMagDiff gs α m v p B-weakSplit m e v p B)/B^6)
      (𝓝[≠]0) (𝓝 (-coeff6 gs α (sourceSum m v p))):=by
  have L:=(actual_many_centre_sextic gp ap m v p reg).1.sub
    (actual_many_mass_F6_vanish m e v p reg)
  rw [sub_zero] at L
  apply L.congr
  intro B
  ring

#print axioms actual_many_mass_F6_vanish
#print axioms actual_multimass_sextic_mismatch
end AdS5CFT4.Moduli.Multi
