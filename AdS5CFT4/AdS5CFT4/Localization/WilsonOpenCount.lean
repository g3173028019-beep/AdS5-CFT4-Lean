import AdS5CFT4.Localization.WilsonOpenBESPhase
import AdS5CFT4.Localization.WilsonOpenBoundary
import AdS5CFT4.Localization.WilsonOpenRational
/-! Correa--Maldacena--Sever arXiv:1203.1913v2 Eq.(56) for
one level-I excitation, no level-II or level-III roots. This
is the asymptotic Bethe equation (large L), not the finite-volume
BTBA. Exact scalar factor with the genuine all-charge physical
BES and boundary Cauchy measure; solve its full real p chart. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonOpen
open Perturbative.BES Perturbative.MagnonRep BoundaryDressing

def correction(g p:ℝ):ℝ:=rat g p-2*boundary g p-2*theta g p (-p)
def cap(g:ℝ):ℝ:=ratCap g+2*boundaryCap g+2*bulkCap g
def count(g:ℝ)(n:ℕ)(p:ℝ):ℝ:=2*(n:ℝ)*p+correction g p
def coord(p:ℝ):ℝ:=p/(4*π)

def source(g:ℝ)(n:ℕ)(p:ℝ):ℂ:=
  (pPlus g (coord p)/pMinus g (coord p))^(2*n)*
    ((1+(pMinus g (coord p))⁻¹^2)/(1+(pPlus g (coord p))⁻¹^2))^2/
    (sigma g (pPlus g (coord p)) (pMinus g (coord p))^2*scalarPhase g p (-p)^2)

lemma coord_read(p:ℝ):2*angle (coord p)=p:=by unfold coord angle;field_simp [Real.pi_ne_zero];ring
lemma coord_chart{p:ℝ}(P:p∈Ioo 0 π):coord p∈Ioo 0 (1/4):=by
  unfold coord
  constructor
  · positivity [P.1]
  · rw [div_lt_iff₀ (by positivity:0<4*π)]
    linarith [P.2]

lemma cap_nonneg(g:ℝ):0≤cap g:=by unfold cap;positivity [ratCap_nonneg g,boundaryCap_nonneg g,bulkCap_nonneg g]
theorem correction_lip(g p q:ℝ):|correction g p-correction g q|≤cap g*|p-q|:=by
  have R:=actual_rat_lip g p q
  have B:=actual_boundary_lip g p q
  have T:=actual_bulk_lip g p q
  unfold correction
  rw [show rat g p-2*boundary g p-2*theta g p (-p)-(rat g q-2*boundary g q-2*theta g q (-q))=
    ((rat g p-rat g q)-2*(boundary g p-boundary g q))-2*(theta g p (-p)-theta g q (-q)) by ring]
  have U:|2*(boundary g p-boundary g q)|≤2*(boundaryCap g*|p-q|):=by
    rw [abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
    exact mul_le_mul_of_nonneg_left B (by norm_num)
  have V:|2*(theta g p (-p)-theta g q (-q))|≤2*(bulkCap g*|p-q|):=by
    rw [abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
    exact mul_le_mul_of_nonneg_left T (by norm_num)
  have W:=add_le_add ((abs_sub _ _).trans (add_le_add R U)) V
  exact ((abs_sub _ _).trans W).trans_eq (by unfold cap;ring)

lemma correction_zero(g:ℝ):correction g 0=0:=by simp [correction,zero_rat,zero_boundary,theta_diagonal]
lemma correction_pi{g:ℝ}(G:0<g):correction g π=0:=by simp [correction,pi_rat,pi_boundary G,bulk_pi]
lemma count_zero(g:ℝ)(n:ℕ):count g n 0=0:=by simp [count,correction_zero]
lemma count_pi{g:ℝ}(G:0<g)(n:ℕ):count g n π=2*(n:ℝ)*π:=by simp [count,correction_pi G]

theorem count_strict{g:ℝ}(n:ℕ)(N:cap g<2*(n:ℝ)):
    StrictMono (count g n):=by
  intro p q H
  have U:=correction_lip g q p
  rw [abs_of_pos (sub_pos.mpr H)] at U
  unfold count
  nlinarith [(abs_le.mp U).1,mul_pos (sub_pos.mpr N) (sub_pos.mpr H)]

theorem count_cont(g:ℝ)(n:ℕ):Continuous (count g n):=by
  have H:LipschitzWith ⟨cap g,cap_nonneg g⟩ (correction g):=by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simp only [Real.dist_eq,NNReal.coe_mk]
    exact correction_lip _ _ _
  unfold count
  exact (continuous_const.mul continuous_id).add H.continuous

lemma phase_neg(t:ℝ):phase (-t)=(phase t)⁻¹:=(Perturbative.BetheFiniteG.phase_inv_flip t).symm

lemma phase_count(g:ℝ)(n:ℕ)(p:ℝ):
    phase (count g n p)=phase p^(2*n)*phase (rat g p)/(phase (boundary g p)^2*phase (theta g p (-p))^2):=by
  unfold count correction
  rw [show 2*(n:ℝ)*p+(rat g p-2*boundary g p-2*theta g p (-p))=
      ((2*n:ℕ):ℝ)*p+rat g p+ -(2*boundary g p)+ -(2*theta g p (-p)) by push_cast;ring,
    phase_add,phase_add,phase_add,←phase_nat_power,phase_neg,phase_neg,
    show 2*boundary g p=boundary g p+boundary g p by ring,phase_add,
    show 2*theta g p (-p)=theta g p (-p)+theta g p (-p) by ring,phase_add,
    ←pow_two,←pow_two,div_eq_mul_inv,mul_inv_rev]
  ring

theorem actual_source{g p:ℝ}(G:0<g)(P:p∈Ioo 0 π)(n:ℕ):
    source g n p=phase (count g n p):=by
  have A:=coord_chart P
  have E:phase p=pPlus g (coord p)/pMinus g (coord p):=by
    rw [physical_momentum G A,z_phase,phase_nat_power,show ((2:ℕ):ℝ)*angle (coord p)=p by exact coord_read p]
  have X:=actual_rat g p
  have S:=actual_boundary G A
  rw [coord_read] at S
  have U:=physical_inverse G A
  have V:=physical_inverse_minus G A
  rw [coord_read] at U V
  rw [U,V] at X
  have D:sigma g (pPlus g (coord p)) (pMinus g (coord p))=phase (boundary g p):=by
    rw [phase_exponential G A,S,phase,mul_comm]
  unfold source
  rw [phase_count,E,X,D,scalarPhase]

#print axioms count_strict
#print axioms actual_source
end AdS5CFT4.Localization.WilsonOpen
