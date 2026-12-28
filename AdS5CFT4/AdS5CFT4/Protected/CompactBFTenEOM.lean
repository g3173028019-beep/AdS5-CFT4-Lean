import AdS5CFT4.Protected.TauScalarSpectrum

/-! Constant-sphere complex three-form sector. The actual ten-dimensional
exterior derivative and curved Hodge/Five-form wedge were previously
computed for general selected harmonics. Here use their k=0 endpoint,
not the mass spectrum as a substitute for its first-order RR coupling.
The 10d IIB linearized EOM, constant axiodilaton and zero background G3
are explicit physical inputs. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.CompactBF
open Finset Complex
open scoped BigOperators

theorem actual_ten_zero_reduced{L:ℝ}(hL:0<L)(B:Field)(x:Chart)
 (hAB:smoothAt (starFieldA L 3 (d5 B)) x)
 (hBB:smoothAt (starFieldA L 2 B) x)
 (I:Slot)(hI:I.card=3)
 (equation:d10 (starG L B (selectedY 0)) (x,basepoint) I univ=
   Complex.I*rrMagneticWedge L B (selectedY 0) (x,basepoint) I):
 d5 (starFieldA L 3 (d5 B)) x I= -(Complex.I*(4/L:ℝ))*d5 B x I:=by
 have R:=reduced_equation L B (selectedY 0) (x,basepoint) (eigenvalue 0 L) hAB
   (TauScalar.smooth_top L 0 _) hBB (TauScalar.smooth_gradient hL 0 _)
   (TauScalar.tau_angular hL 0 _) (TauScalar.angular_nonzero hL 0) I hI equation
 simpa [eigenvalue] using R

theorem actual_zero_mass_input{L:ℝ}(hL:0<L)(B:Field)(x:Chart)(hx:0<x 4)
 (hAB:smoothAt (starFieldA L 3 (d5 B)) x)
 (hBB:smoothAt (starFieldA L 2 B) x)
 (equation:∀I:Slot,I.card=3→d10 (starG L B (selectedY 0)) (x,basepoint) I univ=
   Complex.I*rrMagneticWedge L B (selectedY 0) (x,basepoint) I)
 (I:Slot)(hi:I.card=2):massOp L (massOp L B) x I-(4/L:ℝ)*massOp L B x I=0:=by
 have R:=mass_polynomial hL B x hx 0 hAB (fun J hJ=>by
    simpa using actual_ten_zero_reduced hL B x hAB hBB J hJ (equation J hJ)) I hi
 simpa using R
#print axioms actual_ten_zero_reduced
#print axioms actual_zero_mass_input
end AdS5CFT4.Protected.KK.ThreeForm.CompactBF
