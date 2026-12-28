import AdS5CFT4.Moduli.D3LocalThroatCross
import AdS5CFT4.Moduli.D3DilatonPhaseSpace
/-! Independently measured weak two-gluon phase-space readout in the
massless block colours versus the sum of genuine source-normalized
classical IR throat channels. The low-energy block Gaussian regime
and absence of the heavy W threshold are physical inputs, not an
all-coupling scattering identity. -/
noncomputable section
open Real Finset MeasureTheory Set
open scoped BigOperators
namespace AdS5CFT4.Moduli.Absorb.Throat
open AdS5CFT4.Moduli.Multi
theorem local_channels_vs_weak_same_block {K:ℕ}{gs α κ ω a b:ℝ}(gp:0<gs)(ap:0<α)(hw:0<ω)
 (iib:2*κ^2=(2*π)^7*gs^2*α^4)(m:Fin K→ℕ)(mp:∀j,0<m j)(r:Fin K→ℝ)(hr:∀j,0<r j)
 (ha:0<a)(hab:a<b)(n:Space)(e:Fin 2→Space)
 (unit:sd n n=1)(perp:∀s,sd n (e s)=0)(gram:∀s t,sd (e s) (e t)=if s=t then 1 else 0):
 localChannelSum gs α m ω r=
 1/(2*ω)*(1/2)*(bin a b/(b-a))*allPolarizations (Fintype.card (SameBlock m)) κ ω n e:=by
 rw [actual_same_card,weak_cross_section ha hab hw (rankSquares m) κ n e unit perp gram,
     actual_local_channels gp ap hw iib m mp r hr]
lemma finite_positive_floor {ι:Type*}[Fintype ι](f:ι→ℝ)(hp:∀i,0<f i):
 ∃δ:ℝ,0<δ∧∀i,δ≤f i:=by
 classical
 have H(S:Finset ι):∃δ:ℝ,0<δ∧∀i∈S,δ≤f i:=by
  induction S using Finset.induction_on with
  | empty=>exact ⟨1,one_pos,by simp⟩
  | @insert i s hi ih=>
    obtain ⟨δ,dp,hd⟩:=ih
    refine ⟨min δ (f i),lt_min dp (hp i),?_⟩
    intro j hj
    rcases mem_insert.mp hj with h|h
    · subst j;exact min_le_right _ _
    · exact (min_le_left _ _).trans (hd j h)
 obtain ⟨δ,dp,hd⟩:=H univ
 exact ⟨δ,dp,fun i=>hd i (mem_univ i)⟩
def crossWmass{K:ℕ}(m:Fin K→ℕ)(idx:BlockColor m≃Fin (rankTotal m))
 (x:Positions (rankTotal m))(p:CrossBlock m):ℝ:=
 sqrt (massSq (x (idx p.val.1)-x (idx p.val.2)))
theorem actual_heavy_pair_threshold{K:ℕ}(m:Fin K→ℕ)(idx:BlockColor m≃Fin (rankTotal m))
 (x:Positions (rankTotal m))(site:Fin K→RealSix)(sep:Function.Injective site)
 (sites:∀i a,x (idx ⟨i,a⟩)=site i):
 ∃δ:ℝ,0<δ∧∀p:CrossBlock m,δ≤crossWmass m idx x p:=by
 apply finite_positive_floor
 intro p
 unfold crossWmass
 apply sqrt_pos.2
 have ne:massSq (x (idx p.val.1)-x (idx p.val.2))≠0:=by
  intro e
  exact p.property ((actual_root_mass_block m idx x site sep sites p.val.1 p.val.2).mp e)
 have h:0≤massSq (x (idx p.val.1)-x (idx p.val.2)):=by unfold massSq;positivity
 exact lt_of_le_of_ne h ne.symm
theorem no_two_heavy_below{K:ℕ}(m:Fin K→ℕ)(idx:BlockColor m≃Fin (rankTotal m))
 (x:Positions (rankTotal m))(δ ω E1 E2:ℝ)
 (threshold:∀p:CrossBlock m,δ≤crossWmass m idx x p)
 (hω:ω<2*δ)(p q:CrossBlock m)
 (h1:crossWmass m idx x p≤E1)(h2:crossWmass m idx x q≤E2):
 E1+E2≠ω:=by
 have hp:δ≤E1:=(threshold p).trans h1
 have hq:δ≤E2:=(threshold q).trans h2
 linarith
#print axioms local_channels_vs_weak_same_block
#print axioms actual_heavy_pair_threshold
#print axioms no_two_heavy_below
end AdS5CFT4.Moduli.Absorb.Throat
