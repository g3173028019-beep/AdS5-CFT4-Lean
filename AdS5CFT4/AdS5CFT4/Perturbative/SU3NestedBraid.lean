import AdS5CFT4.Perturbative.SU3NestedContact

/-! Factorized exchange on three actual flavor slots. This is
the braid of the same derived contact amplitude, including its
normalization; no all-loop, finite-size completeness or nested
Bethe ansatz spectrum assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU3Chain
open Complex

abbrev Amp3:=Flavor→Flavor→Flavor→ℂ

def nested12(u v:ℝ)(F:Amp3):Amp3:=
  fun a b c=>nestedS u v (fun x y=>F x y c) a b
def nested23(u v:ℝ)(F:Amp3):Amp3:=
  fun a b c=>nestedS u v (fun x y=>F a x y) b c

theorem actual_nested_braid(u v w:ℝ)(F:Amp3):
    nested12 v w (nested23 u w (nested12 u v F)) =
    nested23 u v (nested12 u w (nested23 v w F)):=by
  funext a b c
  simp only [nested12,nested23,nestedS]
  field_simp [rapidDiff_ne]
  unfold rapidDiff
  ring

theorem actual_nested_unitary(u v:ℝ)(A:Amp):
    nestedS v u (nestedS u v A)=A:=by
  funext a b
  unfold nestedS
  field_simp [rapidDiff_ne]
  unfold rapidDiff
  ring

#print axioms actual_nested_braid
#print axioms actual_nested_unitary
end AdS5CFT4.Perturbative.SU3Chain
