import AdS5CFT4.Perturbative.SL2GeneralFiniteLog

/-! The literal radical energy has a pole-free exact g²-normalized factor,
whose zero-coupling readout is the one-loop root energy 2/(t²+1/4).
This is the asymptotic energy formula, with no wrapping claim. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Finite
open Real Filter Finset MagnonRep BetheFiniteG
open scoped Topology

def energyShift {n:ℕ}(g:ℝ)(r:Fin n→ℝ):ℝ:=∑i,(energy g (momentum (r i))-1)

theorem true_energy_factor {g:ℝ}(G:g≠0)(p:ℝ):
    (energy g p-1)/g^2=16*Real.sin (p/2)^2/(energy g p+1):=by
  have H:energy g p^2=1+16*g^2*Real.sin (p/2)^2:=by unfold energy;rw [Real.sq_sqrt (by positivity)]
  have E:energy g p+1≠0:=by unfold energy; positivity
  field_simp [G,E] <;>nlinarith

theorem one_loop_energy_coord (t:ℝ):8*Real.sin (momentum t/2)^2=2/(t^2+1/4):=by
  rw [(halfTrig t).2]
  have C:=Real.cos_arctan_pos (2*t)
  have D:Real.sin (Real.arctan (2*t))=2*t*Real.cos (Real.arctan (2*t)):=by
    have E:Real.sin (Real.arctan (2*t))/Real.cos (Real.arctan (2*t))=2*t:=by
      rw [←Real.tan_eq_sin_div_cos,Real.tan_arctan]
    exact (div_eq_iff C.ne').mp E
  have P:=Real.sin_sq_add_cos_sq (Real.arctan (2*t))
  rw [D] at P
  field_simp [show t^2+1/4≠0 by positivity]
  nlinarith only [P]

#print axioms true_energy_factor
#print axioms one_loop_energy_coord
end AdS5CFT4.Perturbative.SL2.Finite
