import AdS5CFT4.SUSY.SchurAdS3Variation
import AdS5CFT4.SUSY.SchurSugawaraDictionary
import AdS5CFT4.Moduli.D3Newton
import Mathlib.Data.Matrix.Block
/-! Leading Schur dual Chern--Simons level, in the genuine SU(2)_F block
of SU(4)_R. Bonetti--Rastelli (3.67),(3.68),(3.76)--(3.78).
The original vector multiplet localized action and the standard 5d
maximal-supergravity Maxwell coefficient in unit SO(2) source units
K=L³/(16πG₅) are physical inputs; no complete IIB localized path integral.
Flux and the proved S5 EH reduction independently fix K. The O(1)
difference from the exact boundary finite color is retained. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurBulk
open Real Matrix
open AdS5CFT4.Moduli
open AdS5CFT4.SUSY.Schur (levelN)
abbrev Block:=Matrix (Fin 2) (Fin 2) ℂ
def flavorEmbed(X:Block):Matrix (Fin 2⊕Fin 2) (Fin 2⊕Fin 2) ℂ:=Matrix.fromBlocks 0 0 0 X
theorem fundamental_trace(X Y:Block):
 trace (flavorEmbed X*flavorEmbed Y)=trace (X*Y):=by
 unfold flavorEmbed;rw [Matrix.fromBlocks_multiply]
 simp [Matrix.trace_fromBlocks]
def flavorGenerator:Block:=diagonal ![Complex.I/2,-Complex.I/2]
def unitGenerator:Matrix (Fin 4) (Fin 4) ℂ:=diagonal ![Complex.I/2,Complex.I/2,-Complex.I/2,-Complex.I/2]
theorem actual_trace_ratio:
 trace (flavorEmbed flavorGenerator*flavorEmbed flavorGenerator)= -(1:ℂ)/2 ∧
 trace (unitGenerator*unitGenerator)= -1:=by
 rw [fundamental_trace]
 constructor <;>norm_num [flavorGenerator,unitGenerator,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Fin.sum_univ_two,Fin.sum_univ_four,Complex.I_mul_I] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
def invKinUnit(L G:ℝ):ℝ:=L^3/(16*π*G)
def invKinFlavor(L G:ℝ):ℝ:=
 ((trace (flavorEmbed flavorGenerator*flavorEmbed flavorGenerator)).re/
    (trace (unitGenerator*unitGenerator)).re)*invKinUnit L G
def kinFlavor(L G:ℝ):ℝ:=(invKinFlavor L G)⁻¹
theorem actual_kin_ratio(L G:ℝ):invKinFlavor L G=invKinUnit L G/2:=by
 unfold invKinFlavor;rw [actual_trace_ratio.1,actual_trace_ratio.2];norm_num
 ring
def bulkLevel(L G:ℝ):ℝ:= -8*π^2/kinFlavor L G
theorem level_action_coefficient {R g2:ℝ}(G:0<g2):
 ((2*π*R/g2:ℝ):ℂ)*Complex.I= -Complex.I*((-8*π^2*R/g2:ℝ):ℂ)/(4*(π:ℂ)):=by
 push_cast;field_simp [show (g2:ℂ)≠0 by exact_mod_cast G.ne',(by exact_mod_cast pi_ne_zero:(π:ℂ)≠0)];ring
theorem invKin_flux {gs α L G10 G r:ℝ}(hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(hG:0<G)(hr:0<r)(N:ℕ)
 (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G):
 invKinUnit L G=(N:ℝ)^2/(8*π^2):=by
 have F:=D3_five_newton_factor hg ha hL h10 hG hr N flux iib red
 calc invKinUnit L G=(π*L^3/(8*G))/(2*π^2):=by unfold invKinUnit;field_simp [pi_ne_zero,hG.ne'];ring
      _=_:=by rw [F];ring
theorem localized_dictionary {gs α L G10 G r:ℝ}(hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(hG:0<G)(hr:0<r)(N:ℕ)(H:0<N)
 (flux:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
 (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:EHZeroModeMatches L G10 G):
 kinFlavor L G=16*π^2/(N:ℝ)^2 ∧ bulkLevel L G= -(N:ℝ)^2/2 ∧
 levelN N-bulkLevel L G=1/2 ∧ 6*levelN N-6*bulkLevel L G=3:=by
 have P:(N:ℝ)≠0:=by exact_mod_cast H.ne'
 have K:kinFlavor L G=16*π^2/(N:ℝ)^2:=by
   unfold kinFlavor;rw [actual_kin_ratio,invKin_flux hg ha hL h10 hG hr N flux iib red]
   field_simp [P,pi_ne_zero];ring
 have B:bulkLevel L G= -(N:ℝ)^2/2:=by unfold bulkLevel;rw [K];field_simp [P,pi_ne_zero];ring
 rw [K,B];unfold levelN;constructor;· rfl
 constructor;· rfl
 constructor<;>ring
#print axioms fundamental_trace
#print axioms actual_trace_ratio
#print axioms localized_dictionary
end AdS5CFT4.SUSY.SchurBulk
