import AdS5CFT4.SUSY.RecombinePairCharges
import AdS5CFT4.SUSY.ProjectiveCasimirWeight
import AdS5CFT4.SUSY.RChannelExchangeParity

/-! Paired scalar OPE compatibility of the jointly measured
weights, using the actual projective matrix highest-eigenvalue
and the already-proved genuine angular/relative-coordinate
Bose exchange. Equality of formal highest eigenvalues at
threshold is not existence of a limiting representation. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open ProjectiveCasimir
open RChannel

def pairEig(Δ ell n m:ℂ):ℂ:=
 highestEigen (weight Δ (ell/2) (ell/2) (n-m) (2*m) (n-m))

lemma pairEig_read(Δ ell n m:ℂ):
 pairEig Δ ell n m=Δ*(Δ+4)+ell*(ell+2)-2*(n*(n+3)+m*(m+1)):=by
 unfold pairEig
 rw [eigen_read]
 unfold C_R_twice
 ring

/-- Readout of the actual prospective double-D weights
from RecombinePairCharges: (Δ,ℓ,n,m)→(Δ+1,ℓ−1,n+1,m).
The difference in the matrix-derived highest Casimir
is exactly twice the physical long excess. -/
theorem double_low_casimir_gap(Δ ell n m:ℂ):
 pairEig (Δ+1) (ell-1) (n+1) m-pairEig Δ ell n m=
 2*(Δ-ell-2*n-2):=by
 rw [pairEig_read,pairEig_read]
 ring

/-- For the spinless double-B weights the difference is
four times the original scalar long excess. -/
theorem double_second_casimir_gap(Δ n m:ℂ):
 pairEig (Δ+2) 0 (n+2) m-pairEig Δ 0 n m=
 4*(Δ-2*n-2):=by
 rw [pairEig_read,pairEig_read]
 ring

theorem double_low_wall_degenerate(ell n m:ℂ):
 pairEig (2*n+ell+3) (ell-1) (n+1) m=
 pairEig (2*n+ell+2) ell n m:=by
 rw [pairEig_read,pairEig_read]
 ring

theorem double_second_wall_degenerate(n m:ℂ):
 pairEig (2*n+4) 0 (n+2) m=pairEig (2*n+2) 0 n m:=by
 rw [pairEig_read,pairEig_read]
 ring

def BoseSeed(c:ℝ)(ell n m:ℕ):Prop:=
 ∀v a b:ℝ,a≠b→leadingSeed c ell n m (-v) (1-a) (1-b)=leadingSeed c ell n m v a b

/-- The actual nonzero parent paired leading tensor satisfies
the original Bose exchange if and only if the corresponding
double-D paired leading tensor can satisfy it with any chosen
nonzero coefficient. This applies for ell>0 and m≤n. -/
theorem double_low_bose(c d:ℝ)(hc:c≠0)(hd:d≠0)(ell n m:ℕ)(h:0<ell)(hm:m≤n):
 BoseSeed c ell n m↔BoseSeed d (ell-1) (n+1) m:=by
 unfold BoseSeed
 rw [bose_spin_selection c hc ell n m hm,
  bose_spin_selection d hd (ell-1) (n+1) m (by omega)]
 rw [show (ell-1)+(n+1)+m=ell+n+m by omega]

theorem double_second_bose(c d:ℝ)(hc:c≠0)(hd:d≠0)(n m:ℕ)(hm:m≤n):
 BoseSeed c 0 n m↔BoseSeed d 0 (n+2) m:=by
 unfold BoseSeed
 rw [bose_spin_selection c hc 0 n m hm,bose_spin_selection d hd 0 (n+2) m (by omega)]
 constructor
 · rintro ⟨k,hk⟩;exact ⟨k+1,by omega⟩
 · rintro ⟨k,hk⟩;exact ⟨k-1,by omega⟩

#print axioms double_low_casimir_gap
#print axioms double_second_casimir_gap
#print axioms double_low_wall_degenerate
#print axioms double_second_wall_degenerate
#print axioms double_low_bose
#print axioms double_second_bose
end AdS5CFT4.SUSY.Super.Gap
