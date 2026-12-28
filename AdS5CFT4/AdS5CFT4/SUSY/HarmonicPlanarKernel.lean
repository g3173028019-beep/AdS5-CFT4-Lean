import AdS5CFT4.SUSY.HarmonicMarkedKernel
import Mathlib.Logic.Equiv.Fin.Basic

/-! Finite physical spin-chain links with literal two-site cut and
fixed spectator word. The normalized physical product basis
and the graded permutation phase are explicit. The planar
source is the sum of the cut two-site densities (with no trace
joining). This is not a positivity theorem for the full finite
color normal-ordered Hamiltonian. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarkedAngular.Planar
open FullMixed Finset
open scoped Classical BigOperators

abbrev Word(K L m:ℕ):=Fin (2+m)→Label K L
abbrev Spectator(K L m:ℕ):=Fin m→Label K L

def cut {K L m:ℕ}(τ:Equiv.Perm (Fin (2+m))):LPair K L×Spectator K L m≃Word K L m:=
  (Equiv.prodCongr (finTwoArrowEquiv (Label K L)).symm (Equiv.refl _)).trans
    ((Fin.appendEquiv 2 m).trans (Equiv.piCongrLeft' (fun _=>Label K L) τ))

/-- The pair/spectator coordinates are a genuine permutation of
the physical tensor product basis. A unit phase accounts for
the Koszul sign of passing the marked sites through spectators. -/
structure Cut(K L m:ℕ) where
  order:Equiv.Perm (Fin (2+m))
  phase:Word K L m→ℂ
  unit:∀ w,star (phase w)*phase w=1

def read {K L m:ℕ}(C:Cut K L m)(v:Word K L m→ℂ)(s:Spectator K L m)(u:LPair K L):ℂ:=
  C.phase (cut C.order (u,s))*v (cut C.order (u,s))

def link {K L m:ℕ}(M:Mark K L)(C:Cut K L m)(v:Word K L m→ℂ)(w:Word K L m):ℂ:=
  let (p,s):=(cut C.order).symm w
  star (C.phase w)*∑u:LPair K L,matrixRead M HarmonicPair.integratedH p u*read C v s u

theorem link_energy_read {K L m:ℕ}(M:Mark K L)(C:Cut K L m)(v:Word K L m→ℂ):
    (∑w:Word K L m,star (v w)*link M C v w).re=
      ∑s:Spectator K L m,energy M (read C v s):=by
  have E: (∑w:Word K L m,star (v w)*link M C v w)=
      ∑p:LPair K L,∑s:Spectator K L m,star (read C v s p)*
       (∑u:LPair K L,matrixRead M HarmonicPair.integratedH p u*read C v s u) := by
    rw [←Equiv.sum_comp (cut C.order) (fun w=>star (v w)*link M C v w),
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro s _
    simp only [link,Equiv.symm_apply_apply,read,star_mul]
    ring
  rw [E,Finset.sum_comm]
  change (Complex.reCLM _)=_
  rw [map_sum]
  apply sum_congr rfl
  intro s _
  unfold energy
  change (_:ℂ).re=(_ :ℂ).re
  apply congrArg Complex.re
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  ring

/-- Actual nearest-neighbor planar source in the specified cuts.
Ordinary and cyclic-neighbor lists are obtained by choosing
the physical site permutations (with their graded signs).
No finite-N joining is contained in this operator. -/
def chainH {K L m n:ℕ}(M:Mark K L)(C:Fin n→Cut K L m)(v:Word K L m→ℂ):
    Word K L m→ℂ:=fun w=>∑j:Fin n,link M (C j) v w

theorem chain_energy {K L m n:ℕ}(M:Mark K L)(C:Fin n→Cut K L m)(v:Word K L m→ℂ):
    (∑w:Word K L m,star (v w)*chainH M C v w).re=
      ∑j:Fin n,∑s:Spectator K L m,energy M (read (C j) v s):=by
  simp only [chainH,mul_sum]
  rw [Finset.sum_comm]
  change Complex.reCLM _=_
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  exact link_energy_read M (C j) v

theorem chain_zero_iff {K L m n:ℕ}(M:Mark K L)(h:orthonormal M)
    (C:Fin n→Cut K L m)(v:Word K L m→ℂ):
    (∑w:Word K L m,star (v w)*chainH M C v w).re=0 ↔
      ∀j:Fin n,∀s:Spectator K L m,∀θ:ℝ,
        HarmonicPair.T θ (synth M (read (C j) v s))=synth M (read (C j) v s):=by
  rw [chain_energy]
  have P(j:Fin n)(s:Spectator K L m):0≤energy M (read (C j) v s):=
    compressed_positive M h _
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _=>Finset.sum_nonneg (fun s _=>P j s))]
  simp only [Finset.mem_univ,true_implies]
  constructor
  · intro H j
    have E:∀s:Spectator K L m,energy M (read (C j) v s)=0:=by
      simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun s _=>P j s)).1 (H j)
    intro s
    exact (marked_kernel M h _).1 (E s)
  · intro H j
    exact Finset.sum_eq_zero (fun s _=>(marked_kernel M h _).2 (H j s))

#print axioms link_energy_read
#print axioms chain_zero_iff
end AdS5CFT4.SUSY.MarkedAngular.Planar
