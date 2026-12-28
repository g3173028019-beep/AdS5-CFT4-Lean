import AdS5CFT4.Perturbative.GiantCuntzThreeLoopMatrix
import AdS5CFT4.Perturbative.GiantCuntzVacuumMarginal

/-! Arbitrary finite number of internal Cuntz slots. The genuine
three-loop v† M P0 v expectation is evaluated in the actual
normalized one-loop state, not a postulated eigenvalue. The
2015 three-loop endpoint c-number prescription is source input.
General second-order wavefunction mixing is a separate step. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantCuntz
open Complex Matrix Finset
open scoped ComplexConjugate

def vecActual {k:ℕ}(ξ η:ℂ)(i:Fin k)(l:Fin 6)(ψ:State k):State k:=
  let j:=i.val+1
  ![site ξ η (j+1) (site ξ η (j+1) ψ),site ξ η (j+1) (site ξ η j ψ),
    site ξ η (j+1) (site ξ η (j-1) ψ),site ξ η j (site ξ η j ψ),
    site ξ η j (site ξ η (j-1) ψ),site ξ η (j-1) (site ξ η (j-1) ψ)] l

theorem site_pair_coherent(ξ η:ℂ)(k a b:ℕ)(A:a≤k+1)(B:b≤k+1)(n:Config k):
    site ξ η a (site ξ η b (groundState ξ η k)) n=
      line ξ η k a*line ξ η k b*groundState ξ η k n:=by
  have E:site ξ η b (groundState ξ η k)=fun n=>line ξ η k b*groundState ξ η k n:=
    funext (fun n=>actual_site_coherent ξ η k b n B)
  rw [E,site_scale,actual_site_coherent ξ η k a n A]
  ring

theorem actual_vec_coherent(ξ η:ℂ)(k:ℕ)(i:Fin k)(l:Fin 6)(n:Config k):
    vecActual ξ η i l (groundState ξ η k) n=
      threeVector (line ξ η k (i.val+1)) ((η-ξ)/((k:ℂ)+1)) l*groundState ξ η k n:=by
  let j:=i.val+1
  let d:ℂ:=(η-ξ)/((k:ℂ)+1)
  have P:line ξ η k (j+1)=line ξ η k j+d:=by
    have E:=line_edge ξ η k j
    change line ξ η k (j+1)-line ξ η k j=d at E
    linear_combination E
  have Q:line ξ η k (j-1)=line ξ η k j-d:=by
    have E:=line_edge ξ η k (j-1)
    rw [show j-1+1=j by omega] at E
    change line ξ η k j-line ξ η k (j-1)=d at E
    linear_combination -E
  have Q0:line ξ η k i.val=line ξ η k j-d:=by simpa [j] using Q
  have H:j+1≤k+1:=by have:=i.isLt;omega
  fin_cases l <;> simp [vecActual,threeVector] <;>
    rw [site_pair_coherent ξ η k _ _ (by omega) (by omega)] <;>
    first | rw [show i.val+1+1=j+1 from rfl,P] | skip
  all_goals
    simp only [show i.val+1=j from rfl,P,Q,Q0,d] <;> ring


def projectorDensity {k:ℕ}(ξ η:ℂ)(i:Fin k)(ψ:State k)(n:Config k):ℂ:=
  (fun a=>conj (vecActual ξ η i a ψ n)) ⬝ᵥ
    (threeMatrix *ᵥ (fun b=>vacuumProjection i (vecActual ξ η i b ψ) n))

theorem actual_projector_density(ξ η:ℂ)(k:ℕ)(i:Fin k)(n:Config k):
    projectorDensity ξ η i (groundState ξ η k) n=
      (‖(η-ξ)/((k:ℂ)+1)‖^4*‖vacuumProjection i (groundState ξ η k) n‖^2:ℝ):=by
  let v:=threeVector (line ξ η k (i.val+1)) ((η-ξ)/((k:ℂ)+1))
  let ψ:=groundState ξ η k n
  have E(l:Fin 6):vecActual ξ η i l (groundState ξ η k) n=v l*ψ:=actual_vec_coherent ξ η k i l n
  unfold projectorDensity vacuumProjection
  simp_rw [E]
  by_cases N:n i=0
  · simp only [N,if_true]
    have M:threeMatrix *ᵥ (fun b=>v b*ψ)=fun i=>(threeMatrix *ᵥ v) i*ψ:=by
      funext j
      simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [M]
    have P:((fun a=>conj (v a*ψ)) ⬝ᵥ (fun j=>(threeMatrix *ᵥ v) j*ψ))=
      ((fun a=>conj (v a)) ⬝ᵥ (threeMatrix *ᵥ v))*(ψ*conj ψ):=by
      simp only [dotProduct,map_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [P,actual_three_matrix_form,Complex.mul_conj']
    push_cast
    rfl
  · simp [N,Matrix.mulVec,dotProduct]

theorem actual_projector_expectation {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(k:ℕ)(i:Fin (k+1)):
    HasSum (fun n:Config (k+1)=>(projectorDensity ξ η i (groundState ξ η (k+1)) n).re)
      (‖(η-ξ)/(((k+1:ℕ):ℂ)+1)‖^4*(1-‖coords ξ η (k+1) i‖^2)):=by
  simp_rw [actual_projector_density,Complex.ofReal_re]
  exact (vacuum_marginal k (coords ξ η (k+1)) (coords_inside X Y (k+1)) i).mul_left _

#print axioms actual_projector_density
#print axioms actual_projector_expectation
end AdS5CFT4.Perturbative.GiantCuntz
