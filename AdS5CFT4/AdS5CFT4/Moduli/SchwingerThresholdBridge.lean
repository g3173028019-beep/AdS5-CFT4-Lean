import AdS5CFT4.Moduli.SchwingerStaticGraphs
import AdS5CFT4.Moduli.SchwingerDiskModes
/-! Three independent classical diagnostics locate the same threshold:
real nondegenerate DBI, positive finite-mass static barrier, and
positive finite-radius Euclidean circular instanton barrier. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerStatic
open Real Set Matrix
open AdS5CFT4.Moduli.SchwingerDisk

theorem static_barrier_iff {T L z0 E:ℝ}(tp:0<T)(lp:0<L)(zp:0<z0)(ep:0<E):
    (∃Z>z0,0<staticPotential T L z0 E Z)↔E<critical T L z0:=by
  constructor
  · rintro ⟨Z,hZ,v⟩
    by_contra hn
    exact (not_lt_of_ge ((no_static_barrier tp lp zp (le_of_not_gt hn)).2 Z hZ.le)) v
  · intro hE
    exact ⟨barrierDepth T L E,(barrier_depth tp lp zp ep hE).1,(true_static_barrier tp lp zp ep hE).1⟩
theorem circular_barrier_iff {T L z0 E:ℝ}(tp:0<T)(lp:0<L)(zp:0<z0)(ep:0<E):
    (∃R>0,0<diskAction T L z0 E R)↔E<critical T L z0:=by
  constructor
  · rintro ⟨R,_,hR⟩
    by_contra hn
    exact (not_lt_of_ge (critical_no_barrier tp lp zp (le_of_not_gt hn) R)) hR
  · intro sub
    have h:=actual_saddle tp lp zp ep sub
    exact ⟨starRadius T L z0 E,h.1,h.2.1.symm ▸ strict_subcritical_exponent tp lp zp ep sub⟩
theorem DBI_positive_iff {L z α E:ℝ}(lp:0<L)(zp:0<z)(ap:0<α)(ep:0<E):
    (0< -(electricDBI L z α E).det)↔E<critical (AdS5CFT4.Moduli.stringTension α) L z:=by
  have a:0<L^2/z^2:=by positivity
  have sp:=AdS5CFT4.Moduli.stringScale_pos ap
  rw [DBI_actual_det,mul_pos_iff_of_pos_left (sq_pos_of_pos a),sub_pos,
    sq_lt_sq₀ (mul_pos sp ep).le a.le]
  unfold critical AdS5CFT4.Moduli.stringTension
  rw [show (AdS5CFT4.Moduli.stringScale α)⁻¹*L^2/z^2=(L^2/z^2)/AdS5CFT4.Moduli.stringScale α by ring]
  rw [mul_comm (AdS5CFT4.Moduli.stringScale α) E]
  exact (lt_div_iff₀ sp).symm

theorem independent_threshold_agreement {L z α E:ℝ}(lp:0<L)(zp:0<z)(ap:0<α)(ep:0<E):
    let T:=AdS5CFT4.Moduli.stringTension α
    ((∃Z>z,0<staticPotential T L z E Z)↔0< -(electricDBI L z α E).det) ∧
    ((∃R>0,0<diskAction T L z E R)↔(∃Z>z,0<staticPotential T L z E Z)):=by
  dsimp only
  have tp:0<AdS5CFT4.Moduli.stringTension α:=inv_pos.mpr (AdS5CFT4.Moduli.stringScale_pos ap)
  exact ⟨(static_barrier_iff tp lp zp ep).trans (DBI_positive_iff lp zp ap ep).symm,
    (circular_barrier_iff tp lp zp ep).trans (static_barrier_iff tp lp zp ep).symm⟩
#print axioms independent_threshold_agreement
end AdS5CFT4.Moduli.SchwingerStatic
