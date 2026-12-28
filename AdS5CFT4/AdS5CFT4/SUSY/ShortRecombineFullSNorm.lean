import AdS5CFT4.SUSY.ShortRecombineFullSActions

/-! The total lowering strength of all sixteen physical
S roots on the actual normalized recombination candidate.
All fourteen spectator terms provably vanish; thus the
corner norm suppression is the genuine full odd-root
suppression. Convergence to a nonzero limiting N=4
representation is deliberately not assumed or claimed. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open BigOperators
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}(R:Rep side V)

def fullSNorm(v:V):ℝ:=
 ∑ (s:Bool),∑ (i:Fin 2),∑ (f:Fin 4),‖Sfull R s i f v‖^2

/-- All sixteen actual lowering odd terms reduce to the
two selected ones, only under the independently established
spectator annihilation conditions. -/
theorem full_norm_reduce(v:V)
 (other:∀i f,Sfull R (!side) i f v=0)
 (same:∀i f,f≠extremalFlavor side→Sfull R side i f v=0):
 fullSNorm R v=‖S R 0 v‖^2+‖S R 1 v‖^2:=by
 have E(i:Fin 2):(∑ f:Fin 4,‖Sfull R side i f v‖^2)=‖S R i v‖^2:=by
  rw [Finset.sum_eq_single (extremalFlavor side)]
  · rw [selected_op]
  · intro f _ h
    simp [same i f h]
  · simp
 have O:(∑ i:Fin 2,∑ f:Fin 4,‖Sfull R (!side) i f v‖^2)=0:=by
  simp [other]
 have H:fullSNorm R v=(∑ i:Fin 2,∑ f:Fin 4,‖Sfull R side i f v‖^2)+
      ∑ i:Fin 2,∑ f:Fin 4,‖Sfull R (!side) i f v‖^2:=by
  unfold fullSNorm
  rw [Fintype.sum_bool]
  cases side <;> simp
  <;>abel
 rw [H,O,add_zero]
 simp_rw [E]
 rw [Fin.sum_univ_two]

variable {R}{v:V}{k j:ℝ}(W:SpectatorLaw R)(p:FullOddPrimary R v)
include W p

theorem low_full_reduce:fullSNorm R (unitize (lowDesc R v j))=
 ‖S R 0 (unitize (lowDesc R v j))‖^2+‖S R 1 (unitize (lowDesc R v j))‖^2:=by
 apply full_norm_reduce
 · intro i f;unfold unitize
   rw [map_smul,other_low_zero R W p i f j,smul_zero]
 · intro i f hf;unfold unitize
   rw [map_smul,same_low_zero R W p i f j hf,smul_zero]
theorem second_full_reduce:fullSNorm R (unitize (secondDesc R v))=
 ‖S R 0 (unitize (secondDesc R v))‖^2+‖S R 1 (unitize (secondDesc R v))‖^2:=by
 apply full_norm_reduce
 · intro i f;unfold unitize
   rw [map_smul,other_second_zero R W p i f,smul_zero]
 · intro i f hf;unfold unitize
   rw [map_smul,same_second_zero R W p i f hf,smul_zero]

/-- Exact positive-norm spinful semishort precursor in all
sixteen lowering S roots. -/
theorem low_full_SUP(p0:Primary R v k j)(hv:v≠0)(hj:0<j)(he:0<gapEps k j):
 ‖unitize (lowDesc R v j)‖=1∧fullSNorm R (unitize (lowDesc R v j))=gapEps k j:=by
 rw [low_full_reduce W p]
 exact low_unitized_SUP p0 hv hj he

/-- Exact all-S suppression of the spin-zero prospective
BPS secondary primary. -/
theorem scalar_full_SUP(p0:Primary R v k j)(hv:v≠0)(hj:j=0)(he:1<k):
 ‖unitize (secondDesc R v)‖=1∧fullSNorm R (unitize (secondDesc R v))=2*(k-1):=by
 rw [second_full_reduce W p]
 exact scalar_unitized_SUP p0 hv hj he

#print axioms full_norm_reduce
#print axioms low_full_SUP
#print axioms scalar_full_SUP
end AdS5CFT4.SUSY.Super.Gap
