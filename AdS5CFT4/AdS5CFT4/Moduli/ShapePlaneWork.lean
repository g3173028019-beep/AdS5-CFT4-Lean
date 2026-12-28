import AdS5CFT4.Moduli.ShapePlaneCalibration
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
/-! Weak work measured in a true cutoff box. Gradients are Frechet derivatives
of actual graph functions. Vanishing competitors are tested against the
linearized area current by Stokes, not assumed to satisfy the Jacobi PDE. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real Set Filter MeasureTheory
open scoped Topology
def grad (Y:V→ℝ)(q:V)(i:Fin 3):ℝ:=fderiv ℝ Y q (Pi.single i 1)
def regular (D:Set V)(Y:V→ℝ):Prop:=(∀q∈D,DifferentiableAt ℝ Y q) ∧ ∀i,ContinuousOn (fun q=>grad Y q i) D
def boundary (l u:V)(q:V):Prop:=∃i:Fin 3,q i=l i ∨ q i=u i
def anchored (l u:V)(Y H:V→ℝ)(t:ℝ):Prop:=∀q, boundary l u q → Y q=t*H q
def energy (l u:V)(W H J:V→ℝ):ℝ:=∫q in Icc l u,W q*dot (grad H q) (grad J q)
theorem dot_cont {D:Set V}{g p:V→V} (cg:∀i,ContinuousOn (fun q=>g q i) D)
    (cp:∀i,ContinuousOn (fun q=>p q i) D):ContinuousOn (fun q=>dot (g q) (p q)) D:=
  continuousOn_finsetSum _ fun i _=>(cg i).mul (cp i)
theorem weak_work {l u:V}(box:l≤u)(W H Y:V→ℝ)(t:ℝ)
    (bd:anchored l u Y H t)(R:regular (Icc l u) H)(P:regular (Icc l u) Y)
    (cW:ContinuousOn W (Icc l u))
    (j:∀q∈Icc l u,∀i,DifferentiableAt ℝ (fun x=>W x*grad H x i) q)
    (eq:∀q∈Icc l u,(∑i:Fin 3,grad (fun x=>W x*grad H x i) q i)=0):
    energy l u W H Y=t*energy l u W H H:=by
  let F:=fun (i:Fin 3)(q:V)=>(Y q-t*H q)*(W q*grad H q i)
  let F':=fun (i:Fin 3)(q:V)=>fderiv ℝ (F i) q
  have diff(q:V)(hq:q∈Icc l u)(i:Fin 3):DifferentiableAt ℝ (F i) q:=
    ((P.1 q hq).sub ((R.1 q hq).const_mul t)).mul (j q hq i)
  have currentJet (q:V)(hq:q∈Icc l u)(i:Fin 3):
      F' i q (Pi.single i 1)=(grad Y q i-t*grad H q i)*(W q*grad H q i)+(Y q-t*H q)*grad (fun x=>W x*grad H x i) q i:=by
    have S:=(((P.1 q hq).hasFDerivAt.sub ((R.1 q hq).hasFDerivAt.const_mul t)).mul (j q hq i).hasFDerivAt).fderiv
    have eqd:=congrArg (fun (d:V→L[ℝ] ℝ)=>d (Pi.single i 1)) S
    change (fderiv ℝ (F i) q) (Pi.single i 1)=_ at eqd
    simpa [F',grad,mul_comm,mul_left_comm,mul_assoc,add_comm] using eqd
  have loc(q:V)(hq:q∈Icc l u):(∑i:Fin 3,F' i q (Pi.single i 1))=
      W q*dot (grad H q) (grad Y q)-t*(W q*dot (grad H q) (grad H q)):=by
    simp_rw [currentJet q hq];rw [Finset.sum_add_distrib,←Finset.mul_sum,eq q hq,mul_zero,add_zero]
    simp [dot,Fin.sum_univ_three];ring
  have c(i:Fin 3):ContinuousOn (F i) (Icc l u):=fun q hq=>(diff q hq i).continuousAt.continuousWithinAt
  have ic:IntegrableOn (fun q=>W q*dot (grad H q) (grad Y q)) (Icc l u):=
    (cW.mul (dot_cont R.2 P.2)).integrableOn_compact isCompact_Icc
  have ih:IntegrableOn (fun q=>W q*dot (grad H q) (grad H q)) (Icc l u):=
    (cW.mul (dot_cont R.2 R.2)).integrableOn_compact isCompact_Icc
  have integ:IntegrableOn (fun q=>∑i:Fin 3,F' i q (Pi.single i 1)) (Icc l u):=
    (ic.sub (ih.const_mul t)).congr_fun (fun q hq=>(loc q hq).symm) measurableSet_Icc
  have D:=integral_divergence_of_hasFDerivAt_off_countable' (n:=2) l u box F F' ∅ countable_empty c
    (fun q hq i=>(diff q ⟨fun k=>(hq.1 k trivial).1.le,fun k=>(hq.1 k trivial).2.le⟩ i).hasFDerivAt) integ
  have vac(i:Fin 3)(v:ℝ)(av:v=l i ∨ v=u i)(q:Fin 2→ℝ):F i (i.insertNth v q)=0:=by
    have b:boundary l u (i.insertNth v q):=⟨i,by simpa using av⟩
    simp [F,bd _ b]
  rw [setIntegral_congr_fun measurableSet_Icc loc] at D
  simp only [vac _ _ (Or.inl rfl),vac _ _ (Or.inr rfl),integral_zero,sub_self,Finset.sum_const_zero] at D
  rw [integral_sub ic (ih.const_mul t),integral_const_mul] at D
  exact sub_eq_zero.mp D
#print axioms weak_work
end AdS5CFT4.Moduli.Shape
