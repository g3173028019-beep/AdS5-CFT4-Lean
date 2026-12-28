import AdS5CFT4.Perturbative.GiantCuntzGround

/-! Berenstein–Dzienkowski 1305.2394v2 Eq.(88), initial two-loop
Cuntz correction. The two actual operator squares are written
as measured squared norms in the original occupation space.
The middle commutator is the previously checked vacuum projector;
its insertion is a true second difference, not a classical
coherent approximation. The source normal-ordered two-loop
open determinant Hamiltonian and its loop coefficient are input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantCuntz
open Finset

def edge2 {k:ℕ}(ξ η:ℂ)(ψ:State k)(j:ℕ):State k:=
  edge ξ η (edge ξ η ψ j) j

def secondDiff {k:ℕ}(ξ η:ℂ)(ψ:State k)(i:Fin k):State k:=
  fun n=>edge ξ η ψ (i.val+1) n-edge ξ η ψ i.val n

def twoLoopForm {k:ℕ}(ξ η:ℂ)(ψ:State k):ℝ:=
  ∑'n, ((∑j∈range (k+1),‖edge2 ξ η ψ j n‖^2)+
    ∑i:Fin k,‖vacuumProjection i (secondDiff ξ η ψ i) n‖^2)

theorem site_scale {k:ℕ}(ξ η c:ℂ)(ψ:State k)(j:ℕ)(n:Config k):
    site ξ η j (fun n=>c*ψ n) n=c*site ξ η j ψ n:=by
  unfold site
  split
  · ring
  · split
    · rfl
    · ring

theorem edge_scale {k:ℕ}(ξ η c:ℂ)(ψ:State k)(j:ℕ)(n:Config k):
    edge ξ η (fun n=>c*ψ n) j n=c*edge ξ η ψ j n:=by simp only [edge,site_scale];ring

theorem ground_edge2(ξ η:ℂ)(k j:ℕ)(J:j<k+1)(n:Config k):
    edge2 ξ η (groundState ξ η k) j n=
      ((η-ξ)/((k:ℂ)+1))^2*groundState ξ η k n:=by
  unfold edge2
  have E:edge ξ η (groundState ξ η k) j=(fun n=>((η-ξ)/((k:ℂ)+1))*groundState ξ η k n):=funext (fun n=>actual_edge_coherent ξ η k j n J)
  rw [E]
  rw [edge_scale,actual_edge_coherent ξ η k j n J,pow_two,mul_assoc]

theorem ground_second(ξ η:ℂ)(k:ℕ)(i:Fin k):
    secondDiff ξ η (groundState ξ η k) i=0:=by
  funext n
  unfold secondDiff
  rw [actual_edge_coherent ξ η k _ n (by omega),actual_edge_coherent ξ η k _ n (by omega),sub_self]
  rfl

theorem ground_two_loop_form {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(k:ℕ):
    twoLoopForm ξ η (groundState ξ η k)=‖η-ξ‖^4/((k:ℝ)+1)^3:=by
  unfold twoLoopForm
  have E(n:Config k):(∑j∈range (k+1),‖edge2 ξ η (groundState ξ η k) j n‖^2)+
      ∑i:Fin k,‖vacuumProjection i (secondDiff ξ η (groundState ξ η k) i) n‖^2=
      (‖η-ξ‖^4/((k:ℝ)+1)^3)*‖groundState ξ η k n‖^2:=by
    simp [ground_second,vacuumProjection]
    have H:∀j∈range (k+1),‖edge2 ξ η (groundState ξ η k) j n‖^2=
      ‖(η-ξ)/((k:ℂ)+1)‖^4*‖groundState ξ η k n‖^2:=by
      intro j J
      rw [ground_edge2 ξ η k j (mem_range.mp J),norm_mul,mul_pow,norm_pow,←pow_mul]
    rw [sum_congr rfl H,sum_const,card_range,nsmul_eq_mul,norm_div,div_pow]
    have R:‖(k:ℂ)+1‖=(k:ℝ)+1:=by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    rw [R];push_cast
    field_simp [show (k:ℝ)+1≠0 by positivity] <;>ring
  simp_rw [E]
  rw [tsum_mul_left,(exact_ground_norm X Y k).tsum_eq,mul_one]

def twoLoop(lam:ℝ){k:ℕ}(ξ η:ℂ)(ψ:State k):ℝ:=
  -(1/8)*(lam/(4*Real.pi^2))^2*twoLoopForm ξ η ψ

theorem two_loop_energy_coefficient {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(k:ℕ)(lam:ℝ):
    twoLoop lam ξ η (groundState ξ η k)=
      -(lam/(4*Real.pi^2))^2*‖η-ξ‖^4/(8*((k:ℝ)+1)^3):=by
  unfold twoLoop
  rw [ground_two_loop_form X Y k]
  field_simp [Real.pi_ne_zero,show (k:ℝ)+1≠0 by positivity] <;> ring

#print axioms ground_two_loop_form
#print axioms two_loop_energy_coefficient
end AdS5CFT4.Perturbative.GiantCuntz
