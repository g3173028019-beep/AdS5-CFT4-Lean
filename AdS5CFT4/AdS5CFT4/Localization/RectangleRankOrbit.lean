import AdS5CFT4.Localization.RectangleRankPole
import AdS5CFT4.Localization.InstantonRectangleSector
import Mathlib.Data.Nat.Prime.Basic
/-! # Published rectangle orbit normalization and selected physical sectors
Eq.3.48 of 1912.13365 counts a p×q orbit only once, but includes the
transpose factor 2/(1+δpq). Our literal ordered divisor summation
contains p×q and q×p separately off the diagonal, once on the diagonal.
These identities apply in particular to prime charges with Appendix C
as a supplied theorem, and to the explicit charge-four 2×2 term
(Eq.3.47). They do not assert a kernel proof of Appendix B or general
mixed-orbit Eq.3.48. -/
noncomputable section
open Complex Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.RectangleRank
open InstantonRectangle

def orbitWeight(p q:ℕ):ℂ:=if p=q then 1 else 2

def orbitGrid{N:ℕ}(p q:ℕ)(a:Fin N→ℝ)(i:Fin N)(v:ℂ):ℂ:=
  (∏j:Fin N,rectangle (shifted a i j v) p q)*
    (4/(1+(if p=q then 1 else 0):ℂ)*(1/(p:ℂ)^2+1/(q:ℂ)^2)+
      Complex.I*(2*corr p q)*(∑j:Fin N,1/correctionDen p q (shifted a i j v)))

theorem actual_orbit_weight{N:ℕ}(p q:ℕ)(a:Fin N→ℝ)(i:Fin N)(v:ℂ):
    orbitGrid p q a i v=orbitWeight p q*grid p q a i v:=by
  unfold orbitGrid orbitWeight grid coeff corr
  by_cases H:p=q
  · subst q
    simp
    ring_nf
    simp
  · simp [H]
    ring

theorem orbit_pole_limit{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(i:Fin N)(p q:ℕ)
    (P:0<p)(Q:0<q):
    Tendsto (fun v:ℂ↦(v-Complex.I)*orbitGrid p q a i v) (𝓝[≠] Complex.I)
      (𝓝 (orbitWeight p q*removedRank p q a i Complex.I)):=by
  apply ((actual_grid_pole a A i p q P Q).const_mul (orbitWeight p q)).congr'
  filter_upwards with v
  rw [actual_orbit_weight]
  ring

theorem edge_symm(p q v:ℂ):edge p q v=edge q p v:=by unfold edge;ring_nf
theorem simple_symm(p q v:ℂ):simple p q v=simple q p v:=by unfold simple;ring_nf

theorem residue_symm{N:ℕ}(p q:ℂ)(P:p≠0)(Q:q≠0)(S:p+q≠0)(a:Fin N→ℝ)(i:Fin N):
    residueRank p q a i=residueRank q p a i:=by
  rw [actual_readout p q P Q S,actual_readout q p Q P (by rwa [add_comm])]
  have E:edgeProd p q a i (univ.erase i) Complex.I=edgeProd q p a i (univ.erase i) Complex.I:=by
    unfold edgeProd
    apply prod_congr rfl
    intro j _
    exact edge_symm p q _
  have F:correctionSum p q a i (univ.erase i) Complex.I=correctionSum q p a i (univ.erase i) Complex.I:=by
    unfold correctionSum
    apply sum_congr rfl
    intro j J
    rw [simple_symm p q]
    congr 1
    unfold edgeProd
    apply prod_congr rfl
    intro l _
    exact edge_symm p q _
  rw [E,F]
  ring_nf

def colourReadout{N:ℕ}(p q:ℕ)(a:Fin N→ℝ):ℂ:=∑i:Fin N,residueRank p q a i
def sectorReadout{N:ℕ}(k:ℕ)(a:Fin N→ℝ):ℂ:=∑pq∈pairs k,colourReadout pq.1 pq.2 a

theorem colour_symm{N:ℕ}(p q:ℕ)(P:0<p)(Q:0<q)(a:Fin N→ℝ):
    colourReadout p q a=colourReadout q p a:=by
  unfold colourReadout
  apply sum_congr rfl
  intro i _
  exact residue_symm p q (by exact_mod_cast P.ne') (by exact_mod_cast Q.ne')
    (by exact_mod_cast (Nat.add_pos_left P q).ne') a i

theorem prime_pairs(k:ℕ)(K:k.Prime):pairs k={(1,k),(k,1)}:=by
  ext pq
  rcases pq with ⟨p,q⟩
  constructor
  · intro H
    rcases pair_mem H with ⟨P,Q,E⟩
    have D:p∣k:=⟨q,E.symm⟩
    rcases (Nat.dvd_prime K).1 D with R|R
    · subst p
      simp at E
      simp [E]
    · subst p
      have C:k*q=k*1:=by simpa using E
      have J:q=1:=Nat.eq_of_mul_eq_mul_left K.pos C
      simp [J]
  · intro H
    simp only [mem_insert,mem_singleton,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact all_pairs _ (by norm_num) K.pos (by simp)
    · exact all_pairs _ K.pos (by norm_num) (by simp)

theorem actual_prime_readout{N:ℕ}(k:ℕ)(K:k.Prime)(a:Fin N→ℝ):
    sectorReadout k a=2*colourReadout 1 k a:=by
  unfold sectorReadout
  rw [prime_pairs k K,sum_insert,sum_singleton]
  · rw [←colour_symm 1 k (by decide) K.pos]
    ring
  · simp [K.ne_one]

theorem charge_four_pairs:pairs 4={(1,4),(2,2),(4,1)}:=by decide

theorem actual_four_readout{N:ℕ}(a:Fin N→ℝ):
    sectorReadout 4 a=2*colourReadout 1 4 a+colourReadout 2 2 a:=by
  unfold sectorReadout
  rw [charge_four_pairs,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  rw [←colour_symm 1 4 (by decide) (by decide)]
  ring

theorem square_readout{N:ℕ}(p:ℕ)(P:0<p)(a:Fin N→ℝ):
    colourReadout p p a=∑i:Fin N,(-(2:ℂ)/p)*edgeProd p p a i (univ.erase i) Complex.I:=by
  unfold colourReadout
  apply sum_congr rfl
  intro i _
  have A:(p:ℂ)≠0:=by exact_mod_cast P.ne'
  rw [actual_readout _ _ A A (by exact_mod_cast (Nat.add_pos_left P p).ne')]
  simp
  field_simp [A]
  ring_nf
  simp

#print axioms actual_prime_readout
#print axioms actual_four_readout
#print axioms square_readout
end AdS5CFT4.Localization.RectangleRank
