import AdS5CFT4.Moduli.D3TwoCenterSaddleJet
/-! Reparametrize the actual scalar Cartesian warp path. Isolate the
one-dimensional derivative from any large vector-chart elaboration. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCenter
open Multi Matrix

private theorem scalar_comp_zero(f g:ℝ→ℝ)(f':ℝ)
    (F:HasDerivAt f f' (g 0))(G:HasDerivAt g 0 0):HasDerivAt (f ∘ g) 0 0:=by
  simpa only [mul_zero] using F.comp 0 G

def warpPath(h a b c d:ℝ)(i:Fin 6)(t:ℝ):ℝ:=
  multiWarp h (P a b) (Q c d) (0+t•transverseAxis i)

theorem actual_reparam_path_zero(h:ℝ){a b c d:ℝ}
    (ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)(balance:c/a^5=d/b^5)
    (i:Fin 6)(f:ℝ→ℝ)(f':ℝ)(J:HasDerivAt f f' (warpPath h a b c d i 0)):
    HasDerivAt (f ∘ warpPath h a b c d i) 0 0:=
  scalar_comp_zero f (warpPath h a b c d i) f' J
    (actual_zero_cartesian_jet h ap bp cp dp balance i)

theorem jacobian_zero_reparam_path(h:ℝ){a b c d:ℝ}
    (ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)(balance:c/a^5=d/b^5)
    (f:ℝ→ℝ)(f':ℝ)(J:∀i:Fin 6,HasDerivAt f f' (warpPath h a b c d i 0))
    (A:Matrix (Fin 6) (Fin 6) ℝ)
    (row:∀i,A 0 i=deriv (f ∘ warpPath h a b c d i) 0):A.det=0:=by
  apply Matrix.det_eq_zero_of_row_eq_zero 0
  intro i
  rw [row,(actual_reparam_path_zero h ap bp cp dp balance i f f' (J i)).deriv]

#print axioms actual_reparam_path_zero
#print axioms jacobian_zero_reparam_path
end AdS5CFT4.Moduli.TwoCenter
