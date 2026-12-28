import AdS5CFT4.SUSY.ShortRecombineJointOrder
import AdS5CFT4.SUSY.LongGapDictionary

/-! The two independent wall offsets in physical conformal
energy and SU(4) Dynkin labels. At the simultaneous long wall
the true nested null norm has two factors, not a postulated
product character. Both selected lowering doublets also have
their independent measured strengths on the same normalized
vector, using the true fermionic order sign. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open BPS
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {A:Rep false V}{B:Rep true V}(M:JointLaw A B)
variable {v:V}{k j m l:ℝ}(p:Primary A v k j)(r:Primary B v m l)

lemma unitize_neg(w:V):unitize (-w)= -unitize w:=by
 unfold unitize;rw [norm_neg,smul_neg]

include M p r
theorem double_low_selected_SUP(hv:v≠0)(hj:0<j)(hl:0<l)
 (hk:0<gapEps k j)(hm:0<gapEps m l):
 let w:=unitize (lowDesc B (lowDesc A v j) l)
 ‖w‖=1∧
 (‖S A 0 w‖^2+‖S A 1 w‖^2=gapEps k j)∧
 (‖S B 0 w‖^2+‖S B 1 w‖^2=gapEps m l):=by
 dsimp
 have h:=joint_low_low_other_SUP M p r hv hj hl hk hm
 have t:=joint_low_low_other_SUP (jointLaw_flip M) r p hv hl hj hm hk
 refine ⟨h.1,?_,h.2⟩
 rw [double_low_order A B M,unitize_neg,map_neg,map_neg,norm_neg,norm_neg]
 exact t.2

theorem double_scalar_selected_SUP(hv:v≠0)(hj:j=0)(hl:l=0)
 (hk:1<k)(hm:1<m):
 let w:=unitize (secondDesc B (secondDesc A v))
 ‖w‖=1∧
 (‖S A 0 w‖^2+‖S A 1 w‖^2=2*(k-1))∧
 (‖S B 0 w‖^2+‖S B 1 w‖^2=2*(m-1)):=by
 dsimp
 have h:=joint_second_second_other_SUP M p r hv hj hl hk hm
 have t:=joint_second_second_other_SUP (jointLaw_flip M) r p hv hl hj hm hk
 refine ⟨h.1,?_,h.2⟩
 rw [double_second_order A B M]
 exact t.2

omit M p r
def excessEast(Δ je:ℝ)(a b c:ℕ):ℝ:=Δ-(2+2*je+eastLevel a b c)
def excessWest(Δ jw:ℝ)(a b c:ℕ):ℝ:=Δ-(2+2*jw+westLevel a b c)

lemma physical_east_eps(Δ je:ℝ)(a b c:ℕ):
 gapEps ((Δ-eastLevel a b c)/2) je=excessEast Δ je a b c/2:=by
 unfold gapEps excessEast;ring
lemma physical_west_eps(Δ jw:ℝ)(a b c:ℕ):
 gapEps ((Δ-westLevel a b c)/2) jw=excessWest Δ jw a b c/2:=by
 unfold gapEps excessWest;ring

theorem simultaneous_long_wall{Δ je jw:ℝ}{a b c:ℕ}
 (he:excessEast Δ je a b c=0)(hw:excessWest Δ jw a b c=0):
 2*(je-jw)=(a:ℝ)-(c:ℝ):=by
 simp only [excessEast,excessWest,eastLevel,westLevel] at he hw
 linarith

/-- Common projective radial action and actual Dynkin, energy
and spin eigenreadouts. Highest-state restrictions occur as
actual S/J generator annihilation; the two excesses are
not supplied independently of these physical weights. -/
structure PhysicalDoublePrimary(A:Rep false V)(B:Rep true V)
 (v:V)(Δ je jw:ℝ)(a b c:ℕ):Prop where
 center:A.op (1:SMat)=0
 dynkin:weights A v a b c
 energy:A.op BPS.energy v=(Δ:ℂ) • v
 spinE:A.op (spin false) v=(je:ℂ) • v
 spinW:B.op (spin true) v=(jw:ℂ) • v
 sE:∀i,S A i v=0
 sW:∀i,S B i v=0
 jE:J A v=0
 jW:J B v=0

variable {Δ je jw:ℝ}{a b c:ℕ}
variable (P:PhysicalDoublePrimary A B v Δ je jw a b c)
include P
lemma physical_E_primary:Primary A v ((Δ-eastLevel a b c)/2) je:=by
 exact actual_primary A P.dynkin P.center P.energy P.spinE (P.sE 0) (P.sE 1) P.jE
include M
lemma physical_W_primary:Primary B v ((Δ-westLevel a b c)/2) jw:=by
 have wd:weights B v a b c:=by
  unfold weights
  rw [←M.common]
  exact P.dynkin
 have cz:B.op (1:SMat)=0:=by rw [←M.common];exact P.center
 have en:B.op BPS.energy v=(Δ:ℂ) • v:=by rw [←M.common];exact P.energy
 exact actual_primary B wd cz en P.spinW (P.sW 0) (P.sW 1) P.jW

theorem physical_double_low_norm:
 ‖lowDesc B (lowDesc A v je) jw‖^2=
 jw*(2*jw+1)*je*(2*je+1)*
  excessWest Δ jw a b c*excessEast Δ je a b c*‖v‖^2:=by
 have H:=joint_low_low_norm M (physical_E_primary P) (physical_W_primary M P)
 rw [H]
 unfold lowFactor
 rw [physical_east_eps,physical_west_eps]
 ring

theorem physical_double_low_SUP(hv:v≠0)(hje:0<je)(hjw:0<jw)
 (he:0<excessEast Δ je a b c)(hw:0<excessWest Δ jw a b c):
 let w:=unitize (lowDesc B (lowDesc A v je) jw)
 ‖w‖=1∧
 (‖S A 0 w‖^2+‖S A 1 w‖^2=excessEast Δ je a b c/2)∧
 (‖S B 0 w‖^2+‖S B 1 w‖^2=excessWest Δ jw a b c/2):=by
 have H:=double_low_selected_SUP M (physical_E_primary P) (physical_W_primary M P)
  hv hje hjw (by rw [physical_east_eps];positivity) (by rw [physical_west_eps];positivity)
 rw [physical_east_eps,physical_west_eps] at H
 exact H

#print axioms double_low_selected_SUP
#print axioms double_scalar_selected_SUP
#print axioms simultaneous_long_wall
#print axioms physical_double_low_norm
#print axioms physical_double_low_SUP
end AdS5CFT4.SUSY.Super.Gap
