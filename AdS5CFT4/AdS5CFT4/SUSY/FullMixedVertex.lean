import AdS5CFT4.SUSY.FullMixedModes
import AdS5CFT4.SUSY.SL2FiniteHermitianColor
/-! Genuine finite-color ordered one-loop four-leg operator for any
finite set of marked physical singleton letters, independently even
or odd. Two-site spin density is supplied in the normalized letter
basis (e.g. the oscillator harmonic action). No assumption of
planarity or any fixed trace-length; each derivative acts on the
whole polynomial/exterior state. Physical Beisert vertex is the
known color-contraction formula times its measured spin coefficient.
Hermiticity below only requires Hermiticity of that actual density. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Matrix BigOperators
open SL2Finite (Ix color color_sym color_real)
set_option maxHeartbeats 500000
abbrev LPair(K L:ℕ):=Label K L×Label K L
abbrev CPair(N:ℕ):=Ix N×Ix N
abbrev Packet(K L N:ℕ):=LPair K L×CPair N
def first{K L N:ℕ}(v:Packet K L N):MMode K L N:=(v.1.1,v.2.1)
def second{K L N:ℕ}(v:Packet K L N):MMode K L N:=(v.1.2,v.2.2)
def pairCreate{K L N:ℕ}(v:Packet K L N):Op K L N:=create (first v)*create (second v)
def pairRemove{K L N:ℕ}(v:Packet K L N):Op K L N:=remove (second v)*remove (first v)
theorem pair_adjoint{K L N:ℕ}(v:Packet K L N):Adj (pairCreate v) (pairRemove v):=
 Adj_mul (mode_adjoint (first v)) (mode_adjoint (second v))
def ordered{K L N:ℕ}(u v:Packet K L N):Op K L N:=pairCreate u*pairRemove v
theorem ordered_adjoint{K L N:ℕ}(u v:Packet K L N):Adj (ordered u v) (ordered v u):=
 Adj_mul (pair_adjoint u) (Adj_symm (pair_adjoint v))
def spinHerm{K L:ℕ}(h:LPair K L→LPair K L→ℂ):Prop:=∀u v,star (h u v)=h v u
def coefficient{K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(u v:Packet K L N):ℂ:=
 (-1/(2*(N:ℂ))) * h u.1 v.1 * color u.2.1 u.2.2 v.2.1 v.2.2
theorem coefficient_herm{K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(H:spinHerm h)(u v:Packet K L N):
 star (coefficient h u v)=coefficient h v u:=by
 unfold coefficient
 change (starRingEnd ℂ) ((-1/(2*(N:ℂ)))*h u.1 v.1*color u.2.1 u.2.2 v.2.1 v.2.2)=_
 simp only [map_mul,map_div₀,map_neg,map_one,map_ofNat,starRingEnd_apply]
 have J:star (N:ℂ)=(N:ℂ):=by simp
 have C:star (color u.2.1 u.2.2 v.2.1 v.2.2)=color u.2.1 u.2.2 v.2.1 v.2.2:=color_real _ _ _ _
 rw [J,H u.1 v.1,C,color_sym u.2.1 u.2.2 v.2.1 v.2.2]
def H{K L N:ℕ}(h:LPair K L→LPair K L→ℂ):Op K L N:=
 ∑u:Packet K L N,∑v:Packet K L N,coefficient h u v • ordered u v
theorem actual_H_adjoint{K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(hh:spinHerm h):
 Adj (H (N:=N) h) (H h):=by
 unfold H
 have E:Adj (∑u:Packet K L N,∑v:Packet K L N,coefficient h u v • ordered u v)
   (∑u:Packet K L N,∑v:Packet K L N,coefficient h v u • ordered v u):=by
  apply Adj_sum;intro u _
  apply Adj_sum;intro v _
  have C:=Adj_smul (ordered_adjoint u v) (coefficient h u v)
  rwa [coefficient_herm h hh] at C
 have R:(∑u:Packet K L N,∑v:Packet K L N,coefficient h v u • ordered v u)=
   ∑u:Packet K L N,∑v:Packet K L N,coefficient h u v • ordered u v:=Finset.sum_comm
 rwa [R] at E
theorem actual_eigen_real{K L N:ℕ}(h:LPair K L→LPair K L→ℂ)(hh:spinHerm h)
 (x:Mix K L N)(hx:x≠0)(e:ℂ)(he:H h x=e • x):star e=e:=by
 have E:=actual_H_adjoint h hh x x
 rw [he,gram_smul_left,gram_smul_right] at E
 have F:gram x x≠0:=by intro G;have P:=gram_positive x hx;rw [G] at P;norm_num at P
 exact mul_right_cancel₀ F E
#print axioms pair_adjoint
#print axioms coefficient_herm
#print axioms actual_H_adjoint
#print axioms actual_eigen_real
end AdS5CFT4.SUSY.FullMixed
