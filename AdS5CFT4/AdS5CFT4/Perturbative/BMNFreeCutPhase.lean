import AdS5CFT4.Perturbative.PPThreeSewOverlap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The finite free BMN vacuum-block insertion geometry.
K=J₁+1 counts the available endpoints of the two Z gaps of
the impurity-carrying daughter. Both orientations of
inserting the detached vacuum segment are distinct cuts.
The ordered endpoint parametrization records each exact
gap separation and available insertion place, including
both diagonal boundary placements. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Finset
open AdS5CFT4.Perturbative.PPThreeSew
open scoped ComplexConjugate
variable {K:ℕ}

abbrev Ordered(K:ℕ):= {p:Fin K × Fin K // p.1≤ p.2}
abbrev GapPlacement(K:ℕ):=Σl:Fin K,Fin (K-l.val)

def orderedPlacement(K:ℕ):Ordered K≃GapPlacement K where
  toFun p:=
    ⟨⟨p.val.2.val-p.val.1.val,by
        have A:=p.val.2.isLt;omega⟩,
     ⟨p.val.1.val,by
        have A:=p.val.2.isLt
        have H:p.val.1.val≤ p.val.2.val:=p.property
        dsimp only;omega⟩⟩
  invFun q:=
    ⟨(⟨q.2.val,by have A:=q.2.isLt;omega⟩,
      ⟨q.2.val+q.1.val,by
        have A:=q.2.isLt;omega⟩),by
      change q.2.val≤ q.2.val+q.1.val
      omega⟩
  left_inv p:=by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext;rfl
    · apply Fin.ext
      change p.val.1.val+(p.val.2.val-p.val.1.val)=p.val.2.val
      have H:p.val.1.val≤ p.val.2.val:=p.property
      omega
  right_inv q:=by
    apply Sigma.ext
    · apply Fin.ext
      change q.2.val+q.1.val-q.2.val=q.1.val
      omega
    · apply (Fin.heq_ext_iff _).2
      · rfl
      · congr 1
        change q.2.val+q.1.val-q.2.val=q.1.val
        omega

def localPhase(t:ℝ)(i:Fin K):ℂ:=phase (t*i.val)
def pairPhase(t:ℝ)(i j:Fin K):ℂ:=localPhase t j*star (localPhase t i)

theorem pair_readout(t:ℝ)(i j:Fin K):
    pairPhase t i j=phase (t*((j.val:ℝ)-(i.val:ℝ))):=by
  unfold pairPhase localPhase
  rw [phase_neg,←phase_add]
  congr 1;ring

theorem diagonal_pair(t:ℝ)(i:Fin K):pairPhase t i i=1:=by
  rw [pair_readout,sub_self,mul_zero];simp [phase]

def cutPair(K:ℕ)(t:ℝ):ℂ:=
  ∑i:Fin K,∑j:Fin K,
    ((if i≤ j then pairPhase t i j else 0)+(if j≤ i then pairPhase t i j else 0))

theorem two_orientations(t:ℝ)(i j:Fin K):
    ((if i≤ j then pairPhase t i j else 0)+(if j≤ i then pairPhase t i j else 0))=
      pairPhase t i j+(if i=j then (1:ℂ) else 0):=by
  rcases lt_trichotomy i j with H|E|H
  · simp [H.le,H.not_ge,H.ne]
  · subst j;simp [diagonal_pair]
  · simp [H.le,H.not_ge,H.ne']

def phaseSum(K:ℕ)(t:ℝ):ℂ:=∑i:Fin K,localPhase t i

theorem exact_cut_pair(K:ℕ)(t:ℝ):
    cutPair K t=phaseSum K t*star (phaseSum K t)+(K:ℂ):=by
  unfold cutPair
  simp_rw [two_orientations,sum_add_distrib]
  have E:(∑i:Fin K,∑j:Fin K,if i=j then (1:ℂ) else 0)=(K:ℂ):=by
    simp
  rw [E]
  congr 1
  unfold phaseSum pairPhase
  simp only [star_sum,Finset.sum_mul,Finset.mul_sum]

theorem finite_cut_norm(K:ℕ)(t:ℝ):
    (cutPair K t).re=‖phaseSum K t‖^2+K:=by
  rw [exact_cut_pair]
  simp only [Complex.add_re,Complex.natCast_re,Complex.star_def,Complex.mul_conj']
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

/-- The diagonal K is a real endpoint multiplicity, absent
only after taking the large-charge limit. -/
theorem normalized_cut_pair {K:ℕ}(P:K≠0)(t:ℝ):
    (cutPair K t).re/(K:ℝ)^2=‖phaseSum K t/(K:ℂ)‖^2+1/(K:ℝ):=by
  rw [finite_cut_norm,norm_div,Complex.norm_natCast,div_pow]
  field_simp [show (K:ℝ)≠0 by exact_mod_cast P] <;>ring

theorem positive_triangle(K:ℕ)(t:ℝ):
    (∑i:Fin K,∑j:Fin K,if i≤ j then pairPhase t i j else 0)=
      ∑l:Fin K,((K-l.val:ℕ):ℂ)*phase (t*l.val):=by
  classical
  calc
    _=∑p:Ordered K,pairPhase t p.val.1 p.val.2:=by
      rw [←Fintype.sum_prod_type' (fun i j:Fin K=>if i≤ j then pairPhase t i j else 0),←sum_filter,←sum_subtype_eq_sum_filter,subtype_univ]
    _=_:=by
      rw [Fintype.sum_equiv (orderedPlacement K) _
        (fun q:GapPlacement K=>phase (t*q.1.val))]
      · rw [Fintype.sum_sigma]
        simp [nsmul_eq_mul]
      · intro p
        rw [pair_readout]
        have H:p.val.1.val≤ p.val.2.val:=p.property
        change phase (t*((p.val.2.val:ℝ)-(p.val.1.val:ℝ)))=
          phase (t*((p.val.2.val-p.val.1.val:ℕ):ℝ))
        rw [Nat.cast_sub H]

theorem negative_triangle(K:ℕ)(t:ℝ):
    (∑i:Fin K,∑j:Fin K,if j≤ i then pairPhase t i j else 0)=
      ∑l:Fin K,((K-l.val:ℕ):ℂ)*phase (-t*l.val):=by
  rw [←positive_triangle K (-t),sum_comm]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  simp only [pair_readout]
  congr 1
  congr 1
  ring

theorem weighted_actual_cuts(K:ℕ)(t:ℝ):
    cutPair K t= (∑l:Fin K,((K-l.val:ℕ):ℂ)*phase (t*l.val))+
      (∑l:Fin K,((K-l.val:ℕ):ℂ)*phase (-t*l.val)):=by
  unfold cutPair
  simp_rw [sum_add_distrib]
  rw [positive_triangle,negative_triangle]

#print axioms orderedPlacement
#print axioms exact_cut_pair
#print axioms normalized_cut_pair
end AdS5CFT4.Perturbative.BMNFreeSplit
