import AdS5CFT4.Perturbative.NullPolygonWardFinite
import Mathlib.LinearAlgebra.AffineSpace.Independent
/-! Homogeneous conformal Ward symbol on actual nondegenerate four-
and five-vertex geometries. An arbitrary infinitesimal log-distance
gradient with zero dilation and all special-conformal derivatives
must vanish. The affine rank condition for the pentagon is stated
explicitly; this is pointwise local uniqueness, not a global
analytic-continuation or branch prescription. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullPolygonWard
open Real Finset AdS5CFT4.Moduli

def dualCoordinate(j:Fin 4):Vec:=fun i=>if i=j then (if j=0 then -1 else 1) else 0

theorem coordinate_pair(j:Fin 4)(x:Vec):minkowski4 (dualCoordinate j) x=x j:=by
  fin_cases j <;> simp [minkowski4,dualCoordinate,Fin.sum_univ_four]

theorem four_homogeneous(x:Fin 4→Vec)(a c:ℝ)
    (N:x 0+x 2≠x 1+x 3)(D:a+c=0)
    (K:∀b:Vec,a*(minkowski4 b (x 0)+minkowski4 b (x 2))+
       c*(minkowski4 b (x 1)+minkowski4 b (x 3))=0):
    a=0 ∧ c=0:=by
  by_cases A:a=0
  · exact ⟨A,by linarith⟩
  exfalso
  apply N
  funext j
  have H:=K (dualCoordinate j)
  simp only [coordinate_pair] at H
  have C:c= -a:=by linarith
  rw [C] at H
  have E:a*((x 0 j+x 2 j)-(x 1 j+x 3 j))=0:=by linarith only [H]
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left A)

def shiftedGradient(c:Fin 5→ℝ)(i:Fin 5):ℝ:=c i+c (i-2)

theorem shifted_zero(c:Fin 5→ℝ)(H:∀i,shiftedGradient c i=0):∀i,c i=0:=by
  have H0:=H 0
  have H1:=H 1
  have H2:=H 2
  have H3:=H 3
  have H4:=H 4
  simp only [shiftedGradient] at *
  norm_num at H0 H1 H2 H3 H4
  rw [show (-2:Fin 5)=3 by decide] at H0
  have E0:c 0=0:=by linarith only [H0,H1,H2,H3,H4]
  have E1:c 1=0:=by linarith only [H0,H1,H2,H3,H4]
  have E2:c 2=0:=by linarith only [H0,H1,H2,H3,H4]
  have E3:c 3=0:=by linarith only [H0,H1,H2,H3,H4]
  have E4:c 4=0:=by linarith only [H0,H1,H2,H3,H4]
  intro i
  fin_cases i <;> assumption

theorem five_homogeneous(x:Fin 5→Vec)(c:Fin 5→ℝ)
    (A:AffineIndependent ℝ x)(D:∑ i,c i=0)
    (K:∀b:Vec,∑ i,c i*fiveWeight b x i=0):∀i,c i=0:=by
  let w:=shiftedGradient c
  have W:∑i,w i=0:=by
    unfold w shiftedGradient
    simp only [Fin.sum_univ_five] at D ⊢
    norm_num
    rw [show (-2:Fin 5)=3 by decide]
    linarith only [D]
  have V:(∑i,w i • x i)=0:=by
    funext j
    have J:=K (dualCoordinate j)
    unfold fiveWeight at J
    simp only [coordinate_pair,Fin.sum_univ_five] at J
    unfold w shiftedGradient
    simp only [Fin.sum_univ_five,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    norm_num at J ⊢
    rw [show (-2:Fin 5)=3 by decide]
    linarith only [J]
  exact shifted_zero c (fun i=>A.eq_zero_of_sum_eq_zero W V i (mem_univ _))

/-- Nontrivial six-vertex log cross-ratio weight: any actual
nonzero intervals have exact special conformal invariance. -/
theorem crossRatioLog_jet(b a c d e:Vec)(AD:dist2 a d≠0)
    (CE:dist2 c e≠0)(AE:dist2 a e≠0)(CD:dist2 c d≠0):
    HasDerivAt (fun t=>
      log (dist2 (path b a t) (path b d t))+
      log (dist2 (path b c t) (path b e t))-
      log (dist2 (path b a t) (path b e t))-
      log (dist2 (path b c t) (path b d t))) 0 0 :=by
  have H:=(((log_weight b a d AD).add (log_weight b c e CE)).sub
    (log_weight b a e AE)).sub (log_weight b c d CD)
  convert H using 1 <;> ring

#print axioms four_homogeneous
#print axioms five_homogeneous
#print axioms crossRatioLog_jet
end AdS5CFT4.Perturbative.NullPolygonWard
