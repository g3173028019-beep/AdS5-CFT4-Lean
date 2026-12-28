import AdS5CFT4.Moduli.ShapePlaneWork
/-! The second variation of the actual nonlinear *infimum* of static
graphs on a regular Dirichlet chart. No differentiable family of
nonlinear minimizers is posited. Other surface topologies are not
tested by a graph variational problem. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real Set Filter MeasureTheory
open scoped Topology
def area (l u:V)(W Y:V→ℝ):ℝ:=∫q in Icc l u,W q*sqrt (1+dot (grad Y q) (grad Y q))
def quartic (l u:V)(W H:V→ℝ):ℝ:=∫q in Icc l u,W q*dot (grad H q) (grad H q)^2
def costs(l u:V)(W H:V→ℝ)(t:ℝ):Set ℝ:=
  {s|∃Y:V→ℝ,regular (Icc l u) Y ∧ anchored l u Y H t ∧ s=area l u W Y}
def leastArea(l u:V)(W H:V→ℝ)(t:ℝ):ℝ:=sInf (costs l u W H t)
private theorem gscale {q:V}{H:V→ℝ}(d:DifferentiableAt ℝ H q)(t:ℝ):
    grad (fun x=>t*H x) q=path 0 (grad H q) t:=by
  funext i
  have j:=congrArg (fun (T:V→L[ℝ] ℝ)=>T (Pi.single i 1)) (d.hasFDerivAt.const_mul t).fderiv
  simpa [grad,path] using j
theorem measured_area (l u:V){L:ℝ}(lp:0<L)(G:ℝ)(H:V→ℝ)(z:∀q∈Icc l u,0<q 0):
    area l u (fun q=>factor L G (q 0)) H=∫q in Icc l u,entropy L G (q 0) (grad H q):=by
  apply setIntegral_congr_fun measurableSet_Icc;intro q hq;exact (true_area lp (z q hq) G _).symm
theorem least_bounds {l u:V}(box:l≤u)(W H:V→ℝ)(c:ContinuousOn W (Icc l u))
    (pos:∀q∈Icc l u,0≤W q)(R:regular (Icc l u) H)
    (j:∀q∈Icc l u,∀i,DifferentiableAt ℝ (fun x=>W x*grad H x i) q)
    (pde:∀q∈Icc l u,(∑i:Fin 3,grad (fun x=>W x*grad H x i) q i)=0)
    (t:ℝ)(small:∀q∈Icc l u,t^2*dot (grad H q) (grad H q)≤1):
    (∫q in Icc l u,W q)+t^2/2*energy l u W H H-t^4/2*quartic l u W H ≤ leastArea l u W H t ∧
    leastArea l u W H t ≤ (∫q in Icc l u,W q)+t^2/2*energy l u W H H:=by
  let D:=Icc l u
  let f:=fun q=>dot (grad H q) (grad H q)
  have fc:ContinuousOn f D:=dot_cont R.2 R.2
  have wi:IntegrableOn W D:=c.integrableOn_compact isCompact_Icc
  have ei:IntegrableOn (fun q=>W q*f q) D:=(c.mul fc).integrableOn_compact isCompact_Icc
  have qi:IntegrableOn (fun q=>W q*f q^2) D:=(c.mul (fc.pow 2)).integrableOn_compact isCompact_Icc
  let T:=fun q=>t*H q
  have tr:regular D T:=by
    refine ⟨fun q hq=>(R.1 q hq).const_mul t,fun i=>?_⟩
    apply (continuousOn_const.mul (R.2 i) : ContinuousOn (fun q=>t*grad H q i) D).congr
    intro q hq;change grad T q i=t*grad H q i
    rw [show grad T q=path 0 (grad H q) t from gscale (R.1 q hq) t];simp [path]
  have trial:area l u W T∈costs l u W H t:=⟨T,tr,fun _ _=>rfl,rfl⟩
  have ai{Y:V→ℝ}(P:regular D Y):IntegrableOn (fun q=>W q*sqrt (1+dot (grad Y q) (grad Y q))) D:=
    (c.mul ((continuousOn_const.add (dot_cont P.2 P.2)).sqrt)).integrableOn_compact isCompact_Icc
  have low(y:ℝ)(hy:y∈costs l u W H t):
      (∫q in D,W q)+t^2/2*energy l u W H H-t^4/2*quartic l u W H≤y:=by
    obtain ⟨Y,P,bd,rfl⟩:=hy
    let w:=fun q=>W q*dot (grad H q) (grad Y q)
    have oi:IntegrableOn w D:=(c.mul (dot_cont R.2 P.2)).integrableOn_compact isCompact_Icc
    have m:=setIntegral_mono_on (((wi.add (oi.const_mul t)).sub (ei.const_mul (t^2/2))).sub (qi.const_mul (t^4/2))) (ai P) measurableSet_Icc
      (fun q hq=>show W q+t*w q-t^2/2*(W q*f q)-t^4/2*(W q*f q^2)≤_ by
        convert mul_le_mul_of_nonneg_left (dual_lower t (grad H q) (grad Y q) (small q hq)) (pos q hq) using 1 <;> dsimp [w,f] <;> ring)
    simp only [Pi.sub_apply,Pi.add_apply] at m
    have ia:IntegrableOn (fun q=>W q+t*w q) D:=wi.add (oi.const_mul t)
    have ib:IntegrableOn (fun q=>W q+t*w q-t^2/2*(W q*f q)) D:=ia.sub (ei.const_mul (t^2/2))
    rw [integral_sub ib (qi.const_mul (t^4/2)),integral_sub ia (ei.const_mul (t^2/2)),integral_add wi (oi.const_mul t)] at m
    simp only [integral_const_mul] at m
    have work:=weak_work box W H Y t bd R P c j pde
    change (∫q in D,w q)=t*energy l u W H H at work
    change (∫q in D,W q)+t*(∫q in D,w q)-t^2/2*energy l u W H H-t^4/2*quartic l u W H≤area l u W Y at m
    rw [work] at m;linarith only [m]
  have bdd:BddBelow (costs l u W H t):=⟨_,low⟩
  refine ⟨le_csInf ⟨_,trial⟩ low,(csInf_le bdd trial).trans ?_⟩
  have m:=setIntegral_mono_on (ai tr) (wi.add (ei.const_mul (t^2/2))) measurableSet_Icc
    (fun q hq=>show W q*sqrt (1+dot (grad T q) (grad T q))≤W q+t^2/2*(W q*f q) by
      rw [show grad T q=path 0 (grad H q) t from gscale (R.1 q hq) t]
      convert mul_le_mul_of_nonneg_left (trial_upper t (grad H q)) (pos q hq) using 1 <;> dsimp [f] <;> ring)
  simp only [Pi.add_apply] at m
  rw [integral_add wi (ei.const_mul (t^2/2)),integral_const_mul] at m;exact m
#print axioms measured_area
#print axioms least_bounds
end AdS5CFT4.Moduli.Shape
