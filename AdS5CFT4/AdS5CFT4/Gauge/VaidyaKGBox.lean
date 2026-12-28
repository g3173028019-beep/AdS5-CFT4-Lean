import AdS5CFT4.Gauge.VaidyaKGEnergy
import AdS5CFT4.Gauge.VaidyaKGSymplectic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
/-! Finite rectangular spacetime work identity for genuine smooth
EF scalar solutions. Both radial and null-time face fluxes are retained.
The source term is the independently computed explicit time dependence
of the original action, not a stationary conservation assumption. -/
noncomputable section
namespace AdS5CFT4.Gauge.VaidyaKG
open Real Set MeasureTheory
abbrev World:=Fin 2→ℝ
def leftLine(q:World)(v:ℝ):World:=![v,q 1]
def rightLine(q:World)(r:ℝ):World:=![q 0,r]
theorem left_jet(q:World):HasDerivAt (leftLine q) (Pi.single (0:Fin 2) 1) (q 0):=by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · simpa [leftLine] using hasDerivAt_id' (q 0)
  · simpa [leftLine,Pi.single_apply] using hasDerivAt_const (q 0) (q 1)
theorem right_jet(q:World):HasDerivAt (rightLine q) (Pi.single (1:Fin 2) 1) (q 1):=by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · simpa [rightLine,Pi.single_apply] using hasDerivAt_const (q 1) (q 0)
  · simpa [rightLine] using hasDerivAt_id' (q 1)
theorem left_deriv {F:World→ℝ}{q:World}(H:DifferentiableAt ℝ F q):
    deriv (fun v=>F (leftLine q v)) (q 0)=fderiv ℝ F q (Pi.single 0 1):=by
  exact (H.hasFDerivAt.comp_hasDerivAt_of_eq (q 0) (left_jet q)
    (by ext j;fin_cases j <;>simp [leftLine])).deriv
theorem right_deriv {F:World→ℝ}{q:World}(H:DifferentiableAt ℝ F q):
    deriv (fun r=>F (rightLine q r)) (q 1)=fderiv ℝ F q (Pi.single 1 1):=by
  exact (H.hasFDerivAt.comp_hasDerivAt_of_eq (q 1) (right_jet q)
    (by ext j;fin_cases j <;>simp [rightLine])).deriv
def boxFlux (J:Fin 2→World→ℝ)(l u:World):ℝ:=
  ∑i:Fin 2,((∫p:Fin 1→ℝ in Icc (i.removeNth l) (i.removeNth u),J i (i.insertNth (u i) p))-
    (∫p:Fin 1→ℝ in Icc (i.removeNth l) (i.removeNth u),J i (i.insertNth (l i) p)))
theorem actual_box_divergence {J:Fin 2→World→ℝ}{S:World→ℝ}{l u:World}(box:l≤u)
    (H:∀q∈Icc l u,∀i:Fin 2,DifferentiableAt ℝ (J i) q)
    (C:ContinuousOn S (Icc l u))
    (D:∀q∈Icc l u,deriv (fun v=>J 0 (leftLine q v)) (q 0)+
      deriv (fun r=>J 1 (rightLine q r)) (q 1)=S q):
    boxFlux J l u=∫q in Icc l u,S q:=by
  let P:=fun (i:Fin 2)(q:World)=>fderiv ℝ (J i) q
  have eq(q:World)(hq:q∈Icc l u):(∑i:Fin 2,P i q (Pi.single i 1))=S q:=by
    rw [Fin.sum_univ_two,←left_deriv (H q hq 0),←right_deriv (H q hq 1)]
    exact D q hq
  have F(i:Fin 2):ContinuousOn (J i) (Icc l u):=
    fun q hq=>(H q hq i).continuousAt.continuousWithinAt
  have I:IntegrableOn (fun q=>∑i:Fin 2,P i q (Pi.single i 1)) (Icc l u):=
    (C.integrableOn_compact isCompact_Icc).congr_fun (fun q hq=>(eq q hq).symm) measurableSet_Icc
  have T:=integral_divergence_of_hasFDerivAt_off_countable' (n:=1) l u box J P ∅ countable_empty F
    (fun q hq i=>(H q ⟨fun j=>(hq.1 j trivial).1.le,fun j=>(hq.1 j trivial).2.le⟩ i).hasFDerivAt) I
  rw [setIntegral_congr_fun measurableSet_Icc eq] at T
  exact T.symm
#print axioms actual_box_divergence
end AdS5CFT4.Gauge.VaidyaKG
