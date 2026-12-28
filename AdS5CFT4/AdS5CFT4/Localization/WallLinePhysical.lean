import AdS5CFT4.Localization.WallLineEigen
import AdS5CFT4.Localization.WallClosed
/-! Bind the new analytic line-operator equation to the previously
evaluated *actual nested real* T[SU(N)] quiver partition.
The imaginary argument uses its explicit meromorphic continuation,
not an original real-integral contour with complex FI. -/
noncomputable section
open Finset
open scoped Classical
namespace AdS5CFT4.Localization.WallLine
theorem real_matrix_eq{n:ℕ}(a b:Fin n→ℝ):
    actualMatrix (realV a) (realV b)=WallQuiver.A a b:=by
  ext i j
  unfold actualMatrix realV WallQuiver.A WallHyper.phase WallHyper.q AdS4CFT3.Oscillatory.char
  change Complex.exp _=Complex.exp _
  congr 1
  unfold freq
  push_cast
  ring

theorem real_den_eq{n:ℕ}(b:Fin n→ℝ):
    denC (realV b)=(WallHyper.Δ b:ℂ):=by
  unfold denC root realV WallHyper.Δ WallHyper.s AdS4CFT3.QuantumGas.pairProd
  push_cast
  rfl

theorem wall_measured{n:ℕ}(a b:Fin n→ℝ)(A:Function.Injective a)(B:Function.Injective b):
    wall (realV a) (realV b)=WallQuiver.Z n a b:=by
  unfold wall
  rw [real_matrix_eq,real_den_eq,real_den_eq,WallClosed.quotient a b A B]
  rfl

theorem measured_eigen{n:ℕ}(k:ℕ)(a b:Fin n→ℝ)(At:∑i,a i=0)
    (Ar:Function.Injective a)(Br:Function.Injective b):
    lineOp k (realV a) (realV b)=W k (realV a)*WallQuiver.Z n a b:=by
  rw [true_intertwining k a b At Br,wall_measured a b Ar Br]
#print axioms wall_measured
#print axioms measured_eigen
end AdS5CFT4.Localization.WallLine
