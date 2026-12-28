import AdS5CFT4.Moduli.RGDiskSL6
import AdS5CFT4.Gauge.SO6HiggsKinetic
/-! Original massless gauge vector normalization of the Coulomb
two-disk SL(6) scalar background (SO(4)×SO(2) preserved).
Rather than assume the variable kinetic weight in
hep-th/0009156 Eq.(191), obtain it from the previously independently
checked matrix gauge kinetic and actual scalar disk T.
The input remains the five-dimensional gauged truncation action,
not the entire nonlinear ten-dimensional uplift. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskCurrent
open Real Matrix
open AdS5CFT4.Moduli.RGWall.Disk.CB
open AdS5CFT4.Gauge.SO6

theorem eig_positive {x:ℝ}(hx:0<x)(i:Fin 6):0<eig x i:=by
  unfold eig
  split_ifs <;>positivity

theorem four_block {x:ℝ}(hx:0<x)(i j:Fin 6)(hij:i≠j)
    (hi:2 ≤ i.val)(hj:2 ≤ j.val)(g b f:ℝ):
    gaugeDensity (T x) (plane i j f)= -x^2*f^2/4 ∧
    scalarDensity (T x) (cov g (plane i j b) (T x) 0)=0:=by
  have E:=original_vector_pair (eig x) (fun i=>(eig_positive hx i).ne') i j hij g b f
  unfold T
  rw [E.1,E.2]
  simp only [eig,if_neg (not_lt_of_ge hi),if_neg (not_lt_of_ge hj),sub_self,zero_pow,
    Nat.reduceEqDiff,mul_zero,neg_zero,zero_div]
  constructor <;>field_simp [hx.ne'] <;>ring

theorem two_block {x:ℝ}(hx:0<x)(i j:Fin 6)(hij:i≠j)
    (hi:i.val < 2)(hj:j.val < 2)(g b f:ℝ):
    gaugeDensity (T x) (plane i j f)= -f^2/(4*x^4) ∧
    scalarDensity (T x) (cov g (plane i j b) (T x) 0)=0:=by
  have E:=original_vector_pair (eig x) (fun i=>(eig_positive hx i).ne') i j hij g b f
  unfold T
  rw [E.1,E.2]
  simp only [eig,if_pos hi,if_pos hj,sub_self,zero_pow,Nat.reduceEqDiff,mul_zero,neg_zero,zero_div]
  constructor <;>field_simp [hx.ne'] <;>ring

theorem unbroken_four_commutator (x:ℝ)(i j:Fin 6)(hij:i≠j)
    (hi:2 ≤ i.val)(hj:2 ≤ j.val)(f:ℝ):bracket (plane i j f) (T x)=0:=by
  unfold plane T
  rw [pair_bracket (eig x) i j hij]
  ext r s
  simp [eig,show ¬ i.val ≤ 1 by omega,show ¬ j.val ≤ 1 by omega,pairField]

theorem unbroken_two_commutator (x:ℝ)(i j:Fin 6)(hij:i≠j)
    (hi:i.val < 2)(hj:j.val < 2)(f:ℝ):bracket (plane i j f) (T x)=0:=by
  unfold plane T
  rw [pair_bracket (eig x) i j hij]
  ext r s
  simp [eig,hi,hj,pairField]

#print axioms four_block
#print axioms two_block
#print axioms unbroken_four_commutator
#print axioms unbroken_two_commutator
end AdS5CFT4.Gauge.CoulombDiskCurrent
