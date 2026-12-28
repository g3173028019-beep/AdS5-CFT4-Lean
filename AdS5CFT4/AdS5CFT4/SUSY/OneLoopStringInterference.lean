import AdS5CFT4.SUSY.OneLoopClosedDiscontinuity
import AdS5CFT4.SUSY.LightconeStringContacts

/-! # Quantum interference of the four lowest tree interactions
At leading twist there is one singlet double trace at each even spin.  Its
tree unitarity square therefore has no unresolved mixing weights. We
derive the shape of the one-loop string corrections through x⁶, x=λ⁻¹ᐟ²,
from the separately projected SG, R⁴, D⁴R⁴ and D⁶R⁴ trees.  The polynomial
completion of their square at x≥8 is bookkeeping for *these four trees*,
not the full string theory to that order. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.OneLoopLC
open Hahn TwistFour Localization.IIBR4Constant

/-- Correction to each twist-four eigenvalue, placed in its true spin. -/
def correct (g j:ℝ)(i:ℕ):ℝ:=if i=0 then g else if i=1 then j else 0
def shiftedMode (V g j:ℝ)(i:ℕ):=
  disconnected (2*i)*(gammaSG (2*i)+correct g j i)^2/8*spin (2*i) (1-V)
def correction (V g j:ℝ)(i:ℕ):=shiftedMode V g j i-mode V i

theorem ground_spin (z:ℝ):spin 0 z=block0 z ∧ spin 2 z=block2 z:=by
  norm_num [spin,block0,block2]

theorem finite_change {V:ℝ}(v:0<V)(h:V≤1)(g j:ℝ):
    HasSum (shiftedMode V g j)
      (cut V + ((g^2-8*g)/80*block0 (1-V)+(j^2-2*j)/252*block2 (1-V))):=by
  let S:Finset ℕ:={0,1}
  have C:HasSum (correction V g j) (∑i∈S,correction V g j i):=by
    apply hasSum_sum_of_ne_finset_zero
    intro i t;have I:i≠0 ∧ i≠1:=by simpa [S] using t
    simp [correction,shiftedMode,mode,correct,I]
  have G0:gammaSG 0= -4:=by norm_num [gammaSG]
  have G2:gammaSG 2= -1:=by norm_num [gammaSG]
  have E:(∑i∈S,correction V g j i)=
      (g^2-8*g)/80*block0 (1-V)+(j^2-2*j)/252*block2 (1-V):=by
    simp [S,correction,shiftedMode,mode,correct,G0,G2,norms,ground_spin];ring
  rw [←E];apply (((all_spins v h).1.hasSum).add C).congr_fun
  intro i;unfold correction;ring

def rscalar:ℝ:= -4320*zeta 3/7
def fscalar:ℝ:= -30600*zeta 5
def ftensor:ℝ:= -201600*zeta 5/11
def stensor:ℝ:= 3628800*(zeta 3)^2/11
def gs (x:ℝ):=x^3*rscalar+x^5*fscalar
def gt (x:ℝ):=x^5*ftensor+x^6*stensor

/-- First quantum corrections, normalized by c⁻², per power of x. -/
def order3 (z:ℝ):=432*zeta 3/7*block0 z
def order5 (z:ℝ):=3060*zeta 5*block0 z+1600*zeta 5/11*block2 z
def order6 (z:ℝ):=233280*(zeta 3)^2/49*block0 z-28800*(zeta 3)^2/11*block2 z

/-- x⁸ times the following polynomial is the exact remainder of the four
specified tree diagrams. A new higher-derivative tree can also interfere
with supergravity in the real theory; this does not constrain one. -/
def beyond (x z:ℝ):=(2*rscalar*fscalar+fscalar^2*x^2)/80*block0 z+
    (ftensor^2*x^2+2*ftensor*stensor*x^3+stensor^2*x^4)/252*block2 z

theorem tree_weight (x z:ℝ):
    ((gs x)^2-8*gs x)/80*block0 z+((gt x)^2-2*gt x)/252*block2 z=
    x^3*order3 z+x^5*order5 z+x^6*order6 z+x^8*beyond x z:=by
  unfold gs gt order3 order5 order6 beyond rscalar fscalar ftensor stensor;ring

theorem effective_cut {V:ℝ}(v:0<V)(h:V≤1)(x:ℝ):
    HasSum (shiftedMode V (gs x) (gt x))
      (cut V + (x^3*order3 (1-V)+x^5*order5 (1-V)+x^6*order6 (1-V)+x^8*beyond x (1-V))):=by
  rw [←tree_weight];exact finite_change v h _ _

/-- The string-sector input is exactly the three separately projected
physical Mellin amplitudes, not three free coefficients fitted to the cut. -/
theorem checked_ingredients {V:ℝ}(v:0<V)(h:V≤1):
    (120*zeta 3:ℝ)*coeffLog M0 V=(spectral rscalar 0 (1-V):ℝ) ∧
    (630*zeta 5:ℝ)*coeffLog M2 V=(spectral fscalar ftensor (1-V):ℝ) ∧
    (5040*(zeta 3)^2:ℝ)*coeffLog M3 V=(spectral 0 stensor (1-V):ℝ):=
  ⟨R4_data v h,D4_data v h,D6_data v h⟩

#print axioms effective_cut
#print axioms checked_ingredients
end AdS5CFT4.SUSY.OneLoopLC
