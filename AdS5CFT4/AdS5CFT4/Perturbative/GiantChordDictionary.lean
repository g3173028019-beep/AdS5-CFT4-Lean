import AdS5CFT4.Perturbative.GiantChordEnergy
import AdS5CFT4.Perturbative.GiantCuntzGround

/-! Physical matching of two independently constructed
endpoints. Berenstein–Dzienkowski 1305.2394 supplies
the leading planar collective open-chain Hamiltonian;
Berenstein–Holguin 2010.02236 supplies the giant endpoint
identification within the classical rotating R×S³ ansatz.
The common radius-normalized tension is sqrt(lam)/(2π),
and integer Q=k+1 counts Y insertions. The limit below
is only a comparison of first weak coefficient of the
classical square root, not a proof of all-loop protection. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantChord
open Real Filter
open scoped Topology

def chordEnergy(ξ η:ℂ)(Q lam:ℝ):ℝ:=sqrt (Q^2+lam*‖η-ξ‖^2/(4*π^2))

theorem string_energy {ξ η:ℂ}(E:ξ≠η){lam:ℝ}(L:0<lam)(Q:ℝ):
    rotatingEnergy ξ η (sqrt lam/(2*π)) (fixedOmega ξ η (sqrt lam/(2*π)) Q)=
      chordEnergy ξ η Q lam:=by
  rw [(fixed_charge E (by positivity : 0<sqrt lam/(2*π)) Q).2.2]
  unfold chordEnergy
  congr 1
  rw [div_pow,sq_sqrt L.le]
  ring

theorem first_coefficient(ξ η:ℂ){Q:ℝ}(P:0<Q):
    HasDerivAt (chordEnergy ξ η Q) (‖η-ξ‖^2/(8*π^2*Q)) 0:=by
  have H:HasDerivAt (fun lam:ℝ=>Q^2+lam*‖η-ξ‖^2/(4*π^2))
      (‖η-ξ‖^2/(4*π^2)) 0:=by
    convert (((hasDerivAt_id 0).mul_const (‖η-ξ‖^2)).div_const (4*π^2)).const_add (Q^2) using 1 <;>simp
  have J:=H.sqrt (by simpa using (pow_ne_zero 2 P.ne'))
  unfold chordEnergy
  simp only [zero_mul,zero_div,add_zero,Real.sqrt_sq P.le] at J
  convert J using 1
  ring

theorem leading_dictionary {ξ η:ℂ}(X:‖ξ‖<1)(Y:‖η‖<1)(k:ℕ)(lam:ℝ):
    GiantCuntz.oneLoop lam ξ η (GiantCuntz.groundState ξ η k)=
      lam*deriv (chordEnergy ξ η ((k:ℝ)+1)) 0:=by
  rw [GiantCuntz.ground_one_loop X Y k lam,(first_coefficient ξ η (by positivity:0<(k:ℝ)+1)).deriv]
  ring

#print axioms string_energy
#print axioms leading_dictionary
end AdS5CFT4.Perturbative.GiantChord
