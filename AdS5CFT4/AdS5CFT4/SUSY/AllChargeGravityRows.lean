import AdS5CFT4.SUSY.EdgeChargeFactor
import AdS5CFT4.SUSY.EdgeChargeEuler

/-! # All original log-U rows of the arbitrary 22pp gravitational tree
Before primary/descendant subtraction, the row at any s=4+2j and
charge p=r+2 has the SAME crossed angular kernel as the edge j=r,
after translating t. Only the original S-Gamma residue and vertex
normalization retain r. This is a source of independent tree data,
not the claim that its higher-twist, spin-zero OPE projection equals
this raw angular coefficient. -/
open Real MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ChargeRows
open ChargeEdge StringTowers StrongIntegrated BetaContour AdS4CFT3.MellinContactDoubleFourier

def C (r j:ℕ):ℂ:=(-1:ℂ)^j*(-1:ℂ)^(j-r)/((j.factorial:ℂ)*((j-r).factorial:ℂ))
def t (r:ℕ)(y:ℝ):ℂ:=(r:ℂ)+2*freq y
def crossed (r j:ℕ)(y:ℝ):ℂ:=
  Complex.Gamma (((r:ℂ)+4-t r y)/2)^2*
  Complex.Gamma (((r:ℂ)+4-(2*r+4-(4+2*j)-t r y))/2)^2
def raw (r j:ℕ)(V:ℝ):ℂ:=(V:ℂ)⁻¹^2*∫y,phase y (log V)*(crossed r j y*ChargeEdge.amp r (4+2*j) (t r y))
def logRow (r j:ℕ)(V:ℝ):ℂ:=C r j*raw r j V

theorem original_pole {r j:ℕ}(h:r≤j):Tendsto (outer r j) OneLoopLC.hole (𝓝 (C r j)):=by
  have G:=(signed_gamma j).mul (signed_gamma (j-r))
  have E:((-1:ℂ)^j/(j.factorial:ℂ))*((-1:ℂ)^(j-r)/((j-r).factorial:ℂ))=C r j:=by unfold C;ring
  rw [E] at G;apply G.congr';filter_upwards with l;unfold outer
  rw [Nat.cast_sub h,show l-((j:ℂ)-r)=l+((r:ℂ)-j) by ring];ring

theorem crossed_pairs (r j:ℕ)(y:ℝ):crossed r j y=(pair ((j:ℝ)+2) 2 y)^2:=by
  unfold crossed t pair;push_cast
  rw [show ((r:ℂ)+4-(r+2*freq y))/2=2-freq y by ring,
    show ((r:ℂ)+4-(2*r+4-(4+2*j)-(r+2*freq y)))/2=(j:ℂ)+2+freq y by ring];ring

theorem translated_amp (r j:ℕ)(y:ℝ):
    ChargeEdge.amp r (4+2*j) (t r y)=(numer r/numer j:ℝ)*ChargeEdge.amp j (4+2*j) (t j y):=by
  have hn:numer j≠0:=by unfold numer TwistFour.fac;positivity
  unfold ChargeEdge.amp t;push_cast
  rw [show ((r:ℂ)+2*freq y-(r+2))=2*freq y-2 by ring,show (j:ℂ)+2*freq y-(j+2)=2*freq y-2 by ring,
    show (2*(r:ℂ)+4-(4+2*j)-(r+2*freq y))-(r+2)= -2*j-2-2*freq y by ring,
    show (2*(j:ℂ)+4-(4+2*j)-(j+2*freq y))-(j+2)= -2*j-2-2*freq y by ring]
  rw [div_eq_mul_inv (↑(numer r):ℂ),div_eq_mul_inv (↑(numer j):ℂ),←mul_assoc,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)]

theorem angular (r j:ℕ)(V:ℝ):raw r j V=((numer r/numer j:ℝ):ℂ)*ChargeEdge.row j V:=by
  unfold raw ChargeEdge.row;simp_rw [crossed_pairs,translated_amp r j]
  rw [mul_left_comm ((numer r/numer j:ℝ):ℂ)]
  congr 1;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with y;unfold t;ring

theorem original {r j:ℕ}(h:r≤j){V:ℝ}(v:0<V):
    Tendsto (outer r j) OneLoopLC.hole (𝓝 (C r j)) ∧
    logRow r j V=C r j*((numer r/numer j*strength j*(∫x,euler j (1-V) x):ℝ):ℂ):=by
  refine ⟨original_pole h,?_⟩
  rw [logRow,angular,original_row v];push_cast;ring

#print axioms original
end AdS5CFT4.SUSY.ChargeRows
