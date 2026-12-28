import AdS5CFT4.Moduli.CoulombWeylOrientation
import AdS5CFT4.Moduli.OrbitSpace
import AdS5CFT4.Moduli.CoulombDecayMass
noncomputable section
namespace AdS5CFT4.Moduli.WeylOrientation
open Real Set StaticForce
open scoped BigOperators InnerProductSpace

def twoPosition(n v:D3Transverse)(r t:ℝ):Positions 2:=
 fun a I=>if a=0 then -(r/2)*(circleDirection n v t I) else (r/2)*(circleDirection n v t I)
lemma two_point_zero(n v:D3Transverse)(r t:ℝ):point (twoPosition n v r t) 0=(-(r/2)) • circleDirection n v t:=by
 ext I;simp [point,scalarCoordinates,twoPosition,PiLp.smul_apply,smul_eq_mul]
lemma two_point_one(n v:D3Transverse)(r t:ℝ):point (twoPosition n v r t) 1=(r/2) • circleDirection n v t:=by
 ext I;simp [point,scalarCoordinates,twoPosition,PiLp.smul_apply,smul_eq_mul]
theorem actual_two_displacement(n v:D3Transverse)(r t:ℝ):
 point (twoPosition n v r t) 1-point (twoPosition n v r t) 0=r • circleDirection n v t:=by
 rw [two_point_one,two_point_zero,←sub_smul]
 congr 1 <;>ring
theorem actual_two_traceless(n v:D3Transverse)(r t:ℝ):centered (twoPosition n v r t):=by
 intro I
 rw [Fin.sum_univ_two]
 simp [twoPosition] <;>ring
theorem actual_loop_nondegenerate{n v:D3Transverse}(hn:‖n‖=1)(hv:‖v‖=1)(orth:inner ℝ n v=0)
 {r g:ℝ}(rp:0<r)(gp:0<g)(t:ℝ):physicalMass g (twoPosition n v r t) 0 1=g*r:=by
 rw [norm_point_mass gp,actual_two_displacement,norm_smul,Real.norm_eq_abs,abs_of_pos rp,circle_direction_norm hn hv orth,mul_one]
lemma half_loop_swap(n v:D3Transverse)(r:ℝ)(a:Fin 2):
 twoPosition n v r 0 (Equiv.swap (0:Fin 2) 1 a)=twoPosition n v r π a:=by
 fin_cases a <;>ext I <;>simp [twoPosition,circle_direction_zero,circle_direction_pi,PiLp.neg_apply] <;>ring
theorem actual_half_loop_closed(n v:D3Transverse)(r:ℝ):
 GaugeEquivalent (diagonalScalars (twoPosition n v r 0)) (diagonalScalars (twoPosition n v r π)):=
 (ordered_positions_gauge_iff _ _).mpr ⟨Equiv.swap 0 1,half_loop_swap n v r⟩
theorem actual_half_loop_special(n v:D3Transverse)(r:ℝ):
 ∃U:Matrix.unitaryGroup (Fin 2) ℂ,U.val.det=1 ∧ ∀I,diagonalScalars (twoPosition n v r 0) I*U.val=U.val*diagonalScalars (twoPosition n v r π) I:=
 (special_gauge_iff (by decide:0<2) _ _).mpr (actual_half_loop_closed n v r)
theorem actual_W_root_exchange(g:ℝ):photonCharge g (1:Fin 2) 0= -photonCharge g 0 1:=by
 ext I;simp [photonCharge,root] <;>ring
def orbitAt(n v:D3Transverse)(r t:ℝ):Quotient (WeylOrbit 2):=Quotient.mk _ (twoPosition n v r t)
lemma orbit_half_closed(n v:D3Transverse)(r:ℝ):orbitAt n v r 0=orbitAt n v r π:=
 Quotient.sound (show (WeylOrbit 2).r (twoPosition n v r 0) (twoPosition n v r π) from ⟨Equiv.swap 0 1,half_loop_swap n v r⟩)
theorem no_global_W_orientation_on_loop{n v:D3Transverse}(hn:‖n‖=1)(hv:‖v‖=1)(orth:inner ℝ n v=0)(r:ℝ)
 (selector:Quotient (WeylOrbit 2)→D3Transverse)
 (C:ContinuousOn (fun t=>selector (orbitAt n v r t)) (Icc (0:ℝ) π))
 (pick:∀t∈Icc (0:ℝ) π,selector (orbitAt n v r t)=circleDirection n v t ∨
 selector (orbitAt n v r t)= -circleDirection n v t):False:=
 no_periodic_orientation hn hv orth (fun t=>selector (orbitAt n v r t)) C pick (congrArg selector (orbit_half_closed n v r))
#print axioms actual_loop_nondegenerate
#print axioms actual_half_loop_special
#print axioms no_global_W_orientation_on_loop
end AdS5CFT4.Moduli.WeylOrientation
