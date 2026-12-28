import AdS5CFT4.Perturbative.AdjointBoxTraceless
import AdS5CFT4.Perturbative.AdjointBoxTraceBasis

/-! # Exact one-loop single and double trace relation in the four-gluon sector

Physical input: the N=4 SYM one-loop four-gluon amplitude is the three
unoriented adjoint boxes, with common numerator 2 i K and box scalar
integrals I₄(s,t), I₄(u,t), I₄(s,u). The trace calculation supplies the
subleading-color coefficient, not the dimensional regularization of each
integral. Compare Naculich–Nastase–Schnitzer arXiv:0809.0376 (2.5)–(2.10).
-/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointBox
open Matrix
variable {N : ℕ}

def oneLoopColor (w : Fin 3 → ℂ) (A B C D : M N) : ℂ :=
  w 0 * physicalLoop A B C D + w 1 * physicalLoop A C B D +
  w 2 * physicalLoop A B D C


def daughterCoeff (w : Fin 3 → ℂ) : Fin 3 → ℂ := fun _ =>
  2*(w 0+w 1+w 2)

theorem actual_double_symmetry (A B C D : M N) :
    double A C B D=double A B C D ∧ double A B D C=double A B C D := by
  constructor <;> unfold double
  · rw [Matrix.trace_mul_comm C B]
    ring
  · rw [Matrix.trace_mul_comm D C]
    ring

theorem actual_one_loop (w : Fin 3 → ℂ) (A B C D : M N)
    (a : A.trace=0) (b : B.trace=0) (c : C.trace=0) (d : D.trace=0) :
    oneLoopColor w A B C D =
      tracePacket (fun i => N*w i) (daughterCoeff w) A B C D := by
  rw [oneLoopColor,finiteN_physical_box A B C D a b c d,
    finiteN_physical_box A C B D a c b d,finiteN_physical_box A B D C a b d c,
    (actual_double_symmetry A B C D).1,(actual_double_symmetry A B C D).2]
  unfold tracePacket daughterCoeff double
  ring

/-- The coefficient of the 1/N sector uses a common normalization of the
't Hooft loop coupling. All three double traces have exactly the same coefficient. -/
theorem subleading_relation {N : ℕ} (w : Fin 3 → ℂ) (i : Fin 3) (_hN : 0<N) :
    (N:ℂ)*daughterCoeff w i =
      2*((N:ℂ)*w 0+(N:ℂ)*w 1+(N:ℂ)*w 2) := by
  unfold daughterCoeff
  ring

#print axioms actual_one_loop
#print axioms subleading_relation
end AdS5CFT4.Perturbative.AdjointBox
