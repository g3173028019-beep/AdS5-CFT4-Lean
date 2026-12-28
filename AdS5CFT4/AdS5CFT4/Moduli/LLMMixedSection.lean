import AdS5CFT4.Moduli.LLMCircularGeometry

/-! The LLM product has a four-dimensional base and two three-sphere
factors. The mixed sphere-plane sectional curvature is an *ambient*
ten-dimensional Riemann component, not the intrinsic curvature of a
subsurface. The calculation below uses the full Christoffel contraction
in local coordinates; derivatives within each sphere are arbitrary.
Only orthonormality of the two unit-sphere charts at the readout
point and absence of opposite-sphere dependence are used. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Mixed
inductive Ix where | b (i:Fin 4) | p (i:Fin 3) | m (i:Fin 3)
deriving DecidableEq
open Ix Finset
def all(f:Ix→ℝ):ℝ:=(∑i,f (b i))+(∑i,f (p i))+(∑i,f (m i))
def delta {n:ℕ}(i j:Fin n):ℝ:=if i=j then 1 else 0
/- These are the exact derivative blocks of the doubled warped
metric g=g_base+P g₁+M g₂. bc,pc,mc record unspecialized own-chart
derivatives, which cancel from this curvature even away from normal charts. -/
structure Jet where
  dP : Fin 4 → ℝ
  dM : Fin 4 → ℝ
  bc : Fin 4 → Fin 4→ Fin 4→ℝ
  pc : Fin 3 → Fin 3→ Fin 3→ℝ
  mc : Fin 3 → Fin 3→ Fin 3→ℝ
def dg(J:Jet):Ix→Ix→Ix→ℝ
  | b k,b i,b j=>J.bc k i j
  | b k,p i,p j=>J.dP k*delta i j
  | b k,m i,m j=>J.dM k*delta i j
  | p k,p i,p j=>J.pc k i j
  | m k,m i,m j=>J.mc k i j
  | _,_,_=>0
def gamma(J:Jet)(k i j:Ix):ℝ:=(dg J i k j+dg J j k i-dg J k i j)/2
def inv (ib:Fin 4→Fin 4→ℝ)(P M:ℝ):Ix→Ix→ℝ
  | b i,b j=>ib i j
  | p i,p j=>delta i j/P
  | m i,m j=>delta i j/M
  | _,_=>0
structure BlockChart where
  B : (Fin 4→ℝ)→Fin 4→Fin 4→ℝ
  P : (Fin 4→ℝ)→ℝ
  M : (Fin 4→ℝ)→ℝ
  plus : (Fin 3→ℝ)→Fin 3→Fin 3→ℝ
  minus : (Fin 3→ℝ)→Fin 3→Fin 3→ℝ
abbrev ChartPoint:=(Fin 4→ℝ)×(Fin 3→ℝ)×(Fin 3→ℝ)
def metric (g:BlockChart)(q:ChartPoint):Ix→Ix→ℝ
  | b i,b j=>g.B q.1 i j
  | p i,p j=>g.P q.1*g.plus q.2.1 i j
  | m i,m j=>g.M q.1*g.minus q.2.2 i j
  | _,_=>0
def move(q:ChartPoint)(dir:Ix)(t:ℝ):ChartPoint:=
  match dir with
  | b k=>(Function.update q.1 k (q.1 k+t),q.2.1,q.2.2)
  | p k=>(q.1,Function.update q.2.1 k (q.2.1 k+t),q.2.2)
  | m k=>(q.1,q.2.1,Function.update q.2.2 k (q.2.2 k+t))
def directionD (f:ChartPoint→ℝ)(q:ChartPoint)(i:Ix):ℝ:=deriv (fun t↦f (move q i t)) 0
def second(g:BlockChart)(q:ChartPoint)(i j k l:Ix):ℝ:=
  directionD (fun s↦directionD (fun x↦metric g x k l) s j) q i
def doublePart(g:BlockChart)(q:ChartPoint)(i j:Ix):ℝ:=
  (second g q i j i j+second g q j i j i-second g q i i j j-second g q j j i i)/2
theorem cross_derivatives(g:BlockChart)(q:ChartPoint)(i j:Fin 3):doublePart g q (p i) (m j)=0:=by
  simp [doublePart,second,directionD,metric,move]
/-- A chart produces precisely these first-derivative data at a point,
irrespective of the first derivatives within the two sphere charts. -/
def chartJet(g:BlockChart)(q:ChartPoint):Jet where
  dP k:=directionD (fun z↦g.P z.1) q (b k)
  dM k:=directionD (fun z↦g.M z.1) q (b k)
  bc k i j:=directionD (fun z↦metric g z (b i) (b j)) q (b k)
  pc k i j:=directionD (fun z↦metric g z (p i) (p j)) q (p k)
  mc k i j:=directionD (fun z↦metric g z (m i) (m j)) q (m k)
theorem actual_first (g:BlockChart)(q:ChartPoint)(po:∀i j,g.plus q.2.1 i j=delta i j)
    (mo:∀i j,g.minus q.2.2 i j=delta i j)(k i j:Ix):
    directionD (fun z↦metric g z i j) q k=dg (chartJet g q) k i j:=by
  cases k <;> cases i <;> cases j <;>simp [directionD,move,dg,metric,chartJet,po,mo,delta]
  all_goals rename_i k i j;by_cases h:i=j <;>simp [h]
def riemann(g:BlockChart)(q:ChartPoint)(iv:Ix→Ix→ℝ)(J:Jet)(i j:Ix):ℝ:=
  doublePart g q i j+all (fun k↦all (fun l↦iv k l*
    (gamma J k i j*gamma J l i j-gamma J k i i*gamma J l j j)))
theorem warped_riemann(g:BlockChart)(q:ChartPoint)(ib:Fin 4→Fin 4→ℝ)(J:Jet)(P M:ℝ)(i j:Fin 3):
    riemann g q (inv ib P M) J (p i) (m j)=
      -((∑k,∑l,ib k l*J.dP k*J.dM l)/4):=by
  simp only [riemann,cross_derivatives,zero_add,all,inv,gamma,dg,delta,ite_true,mul_one]
  simp [Finset.sum_neg_distrib,div_eq_mul_inv,Finset.sum_mul]
  congr 1
  funext k;apply sum_congr rfl;intro l hl;ring
theorem height_section (g:BlockChart)(q:ChartPoint)(ib:Fin 4→Fin 4→ℝ)(J:Jet)(P M H p' m':ℝ)
    (axP:∀i,J.dP i=if i=3 then p' else 0)(axM:∀i,J.dM i=if i=3 then m' else 0)
    (iy:ib 3 3=H)(i j:Fin 3):
    riemann g q (inv ib P M) J (p i) (m j)/(P*M)= -H*p'*m'/(4*(P*M)):=by
  rw [warped_riemann];simp only [axP,axM,Finset.sum_ite_eq',mul_ite,ite_mul,mul_zero,zero_mul,
    sum_const_zero,mem_univ,ite_true,iy];ring
#print axioms actual_first
#print axioms height_section
end AdS5CFT4.Moduli.LLM.Mixed
