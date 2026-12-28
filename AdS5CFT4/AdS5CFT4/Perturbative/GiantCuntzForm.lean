import AdS5CFT4.Perturbative.GiantCuntzOccupancy

/-! Genuine quadratic form of the one-loop open Cuntz chain.
The two collective endpoints are complex scalars ξ,η;
there are k dynamical internal slots and k+1 bonds. The
source color/collective Hamiltonian is the open Cuntz Hamiltonian of
Berenstein–Dzienkowski 1305.2394 up to the stated loop
normalization. The bound is proved on every square-summable
occupation amplitude, not just coherent trial packets. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantCuntz
open Finset
set_option maxHeartbeats 120000

def site {k:ℕ}(ξ η:ℂ)(j:ℕ)(ψ:State k)(n:Config k):ℂ:=
  if H:j=0 then ξ*ψ n else
    if J:j≤k then ann ⟨j-1,by omega⟩ ψ n else η*ψ n

def edge {k:ℕ}(ξ η:ℂ)(ψ:State k)(j:ℕ)(n:Config k):ℂ:=
  site ξ η (j+1) ψ n-site ξ η j ψ n

def normSquare {k:ℕ}(ψ:State k):ℝ:=∑'n,‖ψ n‖^2
def form {k:ℕ}(ξ η:ℂ)(ψ:State k):ℝ:=
  ∑'n,∑j∈range (k+1),‖edge ξ η ψ j n‖^2

theorem site_summable {k:ℕ}(ξ η:ℂ)(ψ:State k)(j:ℕ)
    (H:Summable (fun n=>‖ψ n‖^2)):
    Summable (fun n=>‖site ξ η j ψ n‖^2):=by
  by_cases J:j=0
  · simp only [site,dif_pos J,norm_mul,mul_pow]
    exact H.mul_left _
  · by_cases Q:j≤k
    · simp only [site,dif_neg J,dif_pos Q]
      exact ann_square_summable _ ψ H
    · simp only [site,dif_neg J,dif_neg Q,norm_mul,mul_pow]
      exact H.mul_left _

theorem edge_summable {k:ℕ}(ξ η:ℂ)(ψ:State k)(j:ℕ)
    (H:Summable (fun n=>‖ψ n‖^2)):
    Summable (fun n=>‖edge ξ η ψ j n‖^2):=by
  apply (((site_summable ξ η ψ (j+1) H).add (site_summable ξ η ψ j H)).mul_left 2).of_nonneg_of_le
    (fun _=>sq_nonneg _)
  intro n
  unfold edge
  calc
    _≤(‖site ξ η (j+1) ψ n‖+‖site ξ η j ψ n‖)^2:=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
    _≤_:=by nlinarith [sq_nonneg (‖site ξ η (j+1) ψ n‖-‖site ξ η j ψ n‖)]

theorem density_summable {k:ℕ}(ξ η:ℂ)(ψ:State k)
    (H:Summable (fun n=>‖ψ n‖^2)):
    Summable (fun n=>∑j∈range (k+1),‖edge ξ η ψ j n‖^2):=
  summable_sum (fun j _=>edge_summable ξ η ψ j H)

theorem total_edge {k:ℕ}(ξ η:ℂ)(ψ:State k)(n:Config k):
    ∑j∈range (k+1),edge ξ η ψ j n=(η-ξ)*ψ n:=by
  unfold edge
  rw [Finset.sum_range_sub (fun j=>site ξ η j ψ n)]
  have E:(k+1:ℕ)≠0:=by omega
  have F:¬k+1≤k:=by omega
  simp only [site,dif_pos (show (0:ℕ)=0 from rfl),dif_neg E,dif_neg F,dite_true,ite_true]
  ring

theorem density_bound {k:ℕ}(ξ η:ℂ)(ψ:State k)(n:Config k):
    ‖η-ξ‖^2/(k+1:ℕ)*‖ψ n‖^2≤∑j∈range (k+1),‖edge ξ η ψ j n‖^2:=by
  have T:=norm_sum_le (range (k+1)) (fun j=>edge ξ η ψ j n)
  rw [total_edge,norm_mul] at T
  have S:=sum_mul_sq_le_sq_mul_sq (range (k+1)) (fun j:ℕ=>(1:ℝ))
    (fun j=>‖edge ξ η ψ j n‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_one] at S
  have R:=pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) T 2
  rw [mul_pow] at R
  push_cast
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+1)).2
  exact R.trans (by simpa only [mul_comm ((k:ℝ)+1)] using S)

theorem global_form_lower {k:ℕ}(ξ η:ℂ)(ψ:State k)(H:Summable (fun n=>‖ψ n‖^2)):
    ‖η-ξ‖^2/(k+1:ℕ)*normSquare ψ≤form ξ η ψ:=by
  unfold normSquare form
  rw [←tsum_mul_left]
  exact Summable.tsum_le_tsum (density_bound ξ η ψ) (H.mul_left _) (density_summable ξ η ψ H)

#print axioms global_form_lower
end AdS5CFT4.Perturbative.GiantCuntz
