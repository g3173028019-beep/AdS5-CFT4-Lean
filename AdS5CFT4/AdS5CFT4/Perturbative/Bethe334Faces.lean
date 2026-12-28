import AdS5CFT4.Perturbative.Bethe334Network

/-! All 32 physical Wick cases for the cyclically reduced
nonextremal flavor network (two orientations of both cubic
words, two parent quartic types, and four actual matchings).
Each finite check is against representatives of the actual
orbit quotient, not a supplied leading planar coefficient. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Bethe334
open Finset
open AdS5CFT4.Perturbative.BetheColor (cycles_computed)
open AdS5CFT4.Protected.ColorLoops (cycles)
open AdS5CFT4.Protected.Nonextremal334 (pairPerm)

def faces(a b c i j:Bool):ℕ:=
  if c then
    if a=b ∧ ((i=j)↔a=true) then 4 else 2
  else
    if a≠b ∧ i=a ∧ j=b then 4 else 2

set_option maxHeartbeats 1600000 in
theorem actual_faces(a b c i j:Bool):
    cycles (loop a b c (pairPerm i j))=faces a b c i j:=by
  rw [cycles_computed]
  cases a <;>cases b <;>cases c <;>cases i <;>cases j <;>decide +kernel

def chartSum(N:ℕ)(c:Bool):ℂ:=∑ab:Bool×Bool,chart N ab.1 ab.2 c

theorem adjacent_sum(N:ℕ):chartSum N false=2*(N:ℂ)^4+14*(N:ℂ)^2:=by
  unfold chartSum
  simp_rw [measured_chart,actual_faces]
  simp [Fintype.sum_prod_type,Fintype.sum_bool,faces]
  ring
theorem alternating_sum(N:ℕ):chartSum N true=4*(N:ℂ)^4+12*(N:ℂ)^2:=by
  unfold chartSum
  simp_rw [measured_chart,actual_faces]
  simp [Fintype.sum_prod_type,Fintype.sum_bool,faces]
  ring

/-- The actual non-BPS coordinate wave is implemented by
4z times (alternating minus adjacent); its literal parent
trace readout is checked separately. -/
def rawThree(N:ℕ)(z:ℂ):ℂ:=4*z*(chartSum N true-chartSum N false)
theorem rawThree_exact(N:ℕ)(z:ℂ):rawThree N z=8*z*((N:ℂ)^4-(N:ℂ)^2):=by
  unfold rawThree
  rw [alternating_sum,adjacent_sum]
  ring
#print axioms actual_faces
#print axioms rawThree_exact
end AdS5CFT4.Perturbative.Bethe334
