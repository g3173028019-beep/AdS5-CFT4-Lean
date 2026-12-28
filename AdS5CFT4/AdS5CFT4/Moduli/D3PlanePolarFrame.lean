import AdS5CFT4.Moduli.D3IncidentFlux
import AdS5CFT4.Moduli.D3Flux

/-! The sin⁴θ angular weight is read from the actual round S⁵ frame.
The axial incident wave is exp(ix cos θ); four physical tangents to
the latitude S⁴ undergo the same sin θ stretching. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Plane
open Real Finset Matrix
open scoped BigOperators
def dot{n:ℕ}(u v:Fin n→ℝ):ℝ:=∑i,u i*v i
def polar(θ:ℝ)(n:Fin 5→ℝ):Fin 6→ℝ:=Fin.cons (Real.cos θ) (fun j↦Real.sin θ*n j)
def tangent(θ:ℝ)(n:Fin 5→ℝ)(a:ℝ)(u:Fin 5→ℝ):Fin 6→ℝ:=
  Fin.cons (-Real.sin θ*a) (fun j↦Real.cos θ*a*n j+Real.sin θ*u j)
theorem axis_phase(θ x:ℝ)(n:Fin 5→ℝ):Complex.exp (Complex.I*(x:ℂ)*(polar θ n 0:ℂ))=
    Complex.exp (Complex.I*(x:ℂ)*(Real.cos θ:ℂ)):=by simp [polar]
theorem round_metric(θ a b:ℝ)(n u v:Fin 5→ℝ)(unit:dot n n=1)(h1:dot n v=0)(h2:dot u n=0):
    dot (tangent θ n a u) (tangent θ n b v)=a*b+Real.sin θ^2*dot u v :=by
  simp only [dot,Fin.sum_univ_succ,tangent,Fin.cons_zero,Fin.cons_succ] at *
  linear_combination (norm:=ring_nf) (Real.cos θ)^2*a*b*unit+
    (Real.cos θ)*(Real.sin θ)*a*h1+
    (Real.cos θ)*(Real.sin θ)*b*h2+
    a*b*Real.sin_sq_add_cos_sq θ
def frame(θ:ℝ)(n:Fin 5→ℝ)(e:Fin 4→Fin 5→ℝ):Fin 5→Fin 6→ℝ:=
  Fin.cons (tangent θ n 1 0) (fun j↦tangent θ n 0 (e j))
theorem latitude_density {θ:ℝ}(ht:0<θ)(hp:θ<π)(n:Fin 5→ℝ)(e:Fin 4→Fin 5→ℝ)
    (unit:dot n n=1)(orth:∀j,dot n (e j)=0 ∧ dot (e j) n=0)
    (gram:∀i j,dot (e i) (e j)=if i=j then 1 else 0):
    Real.sqrt |(Matrix.of fun i j↦dot (frame θ n e i) (frame θ n e j)).det|=weight θ :=by
  have z1:dot n 0=0:=by simp [dot]
  have z2:dot 0 n=0:=by simp [dot]
  have eq:(Matrix.of fun i j↦dot (frame θ n e i) (frame θ n e j)) =
      diagonal (Fin.cons (1:ℝ) (fun _ :Fin 4↦Real.sin θ^2)):=by
    ext i j
    refine Fin.cases ?_ (fun k↦?_) i <;> refine Fin.cases ?_ (fun l↦?_) j
    · simp only [Matrix.of_apply,frame,Fin.cons_zero]
      rw [round_metric θ 1 1 n 0 0 unit z1 z2];simp [dot,diagonal_apply]
    · simp only [Matrix.of_apply,frame,Fin.cons_zero,Fin.cons_succ]
      rw [round_metric θ 1 0 n 0 (e l) unit (orth l).1 z2];simp [dot,diagonal_apply,Ne.symm (Fin.succ_ne_zero l)]
    · simp only [Matrix.of_apply,frame,Fin.cons_zero,Fin.cons_succ]
      rw [round_metric θ 0 1 n (e k) 0 unit z1 (orth k).2];simp [dot,diagonal_apply]
    · simp only [Matrix.of_apply,frame,Fin.cons_succ]
      rw [round_metric θ 0 0 n (e k) (e l) unit (orth l).1 (orth k).2,gram];simp [diagonal_apply]
  rw [eq,det_diagonal]
  simp [Fin.prod_univ_succ,weight,show ((Real.sin θ)^2)^4=((Real.sin θ)^4)^2 by ring,
    Real.sqrt_sq (by positivity : 0≤(Real.sin θ)^4),abs_of_pos (Real.sin_pos_of_pos_of_lt_pi ht hp)]
#print axioms latitude_density
end AdS5CFT4.Moduli.Absorb.Plane
