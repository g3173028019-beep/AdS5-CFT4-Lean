import AdS5CFT4.Perturbative.GiantCuntzOccupancy

/-! Exact probability of zero occupancy at any internal site of the
genuine normalized infinite Cuntz coherent packet. The arbitrary
marked coordinate is separated by the actual insertNth equivalence;
this is not an independent probabilistic ansatz for the P0 term. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantCuntz
open Finset

theorem vacuum_marginal(k:ℕ)(z:Fin (k+1)→ℂ)(H:∀i,‖z i‖<1)(i:Fin (k+1)):
    HasSum (fun n:Config (k+1)=>‖vacuumProjection i (coherent z) n‖^2) (1-‖z i‖^2):=by
  let f:ℕ→ℝ:=fun n=>if n=0 then ‖amplitude (z i) 0‖^2 else 0
  let g:Config k→ℝ:=fun n=>‖coherent (fun j=>z (i.succAbove j)) n‖^2
  have A:HasSum f (1-‖z i‖^2):=by
    unfold f
    convert hasSum_ite_eq (0:ℕ) (‖amplitude (z i) 0‖^2) using 1
    rw [site_square _ (H i)]
    simp
  have B:HasSum g 1:=normalized_coherent k (fun j=>z (i.succAbove j)) (fun j=>H (i.succAbove j))
  have F:Summable (fun n=>‖f n‖):=by
    apply A.summable.norm
  have G:Summable (fun n=>‖g n‖):=B.summable.norm
  have C:=summable_mul_of_summable_norm F G
  have T:(∑'n:ℕ×Config k,f n.1*g n.2)=1-‖z i‖^2:=by
    rw [←tsum_mul_tsum_of_summable_norm F G,A.tsum_eq,B.tsum_eq,mul_one]
  let e:=Fin.insertNthEquiv (fun _:Fin (k+1)=>ℕ) i
  have E:(fun n:ℕ×Config k=>‖vacuumProjection i (coherent z) (e n)‖^2)=
      fun n=>f n.1*g n.2:=by
    funext n
    obtain ⟨a,b⟩:=n
    have I:e (a,b) i=a:=by simp [e,Fin.insertNthEquiv_apply]
    have J(j:Fin k):e (a,b) (i.succAbove j)=b j:=by simp [e,Fin.insertNthEquiv_apply]
    unfold vacuumProjection f g
    rw [I]
    by_cases Z:a=0
    · rw [if_pos Z,if_pos Z,coherent_square,Fin.prod_univ_succAbove _ i,I,Z]
      simp only [J, e, Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
      rw [←coherent_square]
    · simp [Z]
  apply e.hasSum_iff.mp
  change HasSum (fun n:ℕ×Config k=>‖vacuumProjection i (coherent z) (e n)‖^2) _
  rw [E,←T]
  exact C.hasSum

#print axioms vacuum_marginal
end AdS5CFT4.Perturbative.GiantCuntz
