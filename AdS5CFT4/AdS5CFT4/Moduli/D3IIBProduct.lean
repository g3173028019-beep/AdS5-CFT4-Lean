import AdS5CFT4.Moduli.D3ThroatFrames

/-! Product Ricci as a *single trace*, including the mixed components.
In the two independent embedded quadrics, the ambient product projection
differentiates componentwise; there are no Christoffel terms coupling the
factors. The actual RR contractions are then compared in the same frame. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB
open Matrix BigOperators
open AdS5CFT4.Perturbative.Penrose
abbrev Pair6:=V 6×V 6
def gp (x y:Pair6):ℝ := g adsSign x.1 y.1+g sphereSign x.2 y.2
def splitShape (x y z:Pair6):Pair6 :=
  (shapeR adsSign (-1) x.1 y.1 z.1,shapeR sphereSign 1 x.2 y.2 z.2)
def dProductCurv (p u v U W st ts:Pair6):Pair6 :=
  (curv adsSign (-1) p.1 u.1 v.1 U.1 W.1 st.1 ts.1,
   curv sphereSign 1 p.2 u.2 v.2 U.2 W.2 st.2 ts.2)

theorem product_connection_curvature {p u v z U W st ts:Pair6}
    (pp : g adsSign p.1 p.1= -1 ∧ g sphereSign p.2 p.2=1)
    (du : g adsSign p.1 u.1=0 ∧ g sphereSign p.2 u.2=0)
    (dv : g adsSign p.1 v.1=0 ∧ g sphereSign p.2 v.2=0)
    (uZ : g adsSign p.1 U.1= -g adsSign u.1 z.1 ∧ g sphereSign p.2 U.2= -g sphereSign u.2 z.2)
    (vZ : g adsSign p.1 W.1= -g adsSign v.1 z.1 ∧ g sphereSign p.2 W.2= -g sphereSign v.2 z.2)
    (mixed : st=ts) : dProductCurv p u v U W st ts=splitShape u v z := by
  subst ts
  exact Prod.ext (projected_curvature _ (by norm_num) pp.1 du.1 dv.1 uZ.1 vZ.1 rfl)
    (projected_curvature _ one_ne_zero pp.2 du.2 dv.2 uZ.2 vZ.2 rfl)

def traceVector (p:Pair6) : Fin 6 ⊕ Fin 6 → Pair6
  | .inl i => (proj adsSign (-1) p.1 (evec i),0)
  | .inr i => (0,proj sphereSign 1 p.2 (evec i))
def traceSign : Fin 6 ⊕ Fin 6→ℝ := Sum.elim adsSign sphereSign
def productRicci (p y z:Pair6):ℝ :=
  ∑i,traceSign i*gp (traceVector p i) (splitShape (traceVector p i) y z)

@[simp] theorem gz_left {n:ℕ} (s u:V n) : g s 0 u=0 := by simp [g]
@[simp] theorem gz_right {n:ℕ} (s u:V n) : g s u 0=0 := by simp [g]
@[simp] theorem ric_left {n:ℕ} (s:V n) (c:ℝ) (p v:V n) : quadricRicci s c p 0 v=0 := by
  simp [quadricRicci,shapeR]
@[simp] theorem ric_right {n:ℕ} (s:V n) (c:ℝ) (p u:V n) : quadricRicci s c p u 0=0 := by
  simp [quadricRicci,shapeR]

theorem trace_splits (p y z:Pair6) : productRicci p y z =
    quadricRicci adsSign (-1) p.1 y.1 z.1+quadricRicci sphereSign 1 p.2 y.2 z.2 := by
  simp [productRicci,Fintype.sum_sum_type,traceVector,traceSign,gp,splitShape,quadricRicci]

abbrev FI:=Fin 5⊕Fin 5
def join : FI→RR.IX := Sum.elim (Fin.castAdd 5) (Fin.natAdd 5)
theorem join_onto : Function.Surjective join := by
  intro i; exact (show ∀a:Fin 10,∃j:FI,join j=a by decide) i
def position (z:ℝ) (x:Four) (s:FiveSphere):Pair6 :=
  (ambientCoords (poinc z x),fun k↦(s:D3Transverse) k)
def adapted (L z:ℝ) (x:Four) (s:FiveSphere): FI→Pair6
  | .inl i => (ambientCoords (AF L z x i),0)
  | .inr i => (0,fun k↦SF L s i k)
def tenRicci (L z:ℝ) (x:Four) (s:FiveSphere) (i j:FI) :=
  productRicci (position z x s) (adapted L z x s i) (adapted L z x s j)

theorem left_src (f:ℝ) (i j:Fin 5) :
    RR.RRstress f (join (.inl i)) (join (.inl j))= -f^2/4*flat5 i j := by
  rw [RR.signed_source]
  have wt : RR.orientWeight (join (.inl i))= -1 :=
    (show ∀i:Fin 5,RR.orientWeight (join (.inl i))= -1 by decide) i
  have mt : RR.frameMetric (join (.inl i)) (join (.inl j))=flat5 i j := by
    fin_cases i <;> fin_cases j <;> norm_num [RR.frameMetric,RR.eta,join,flat5,Fin.ext_iff]
  rw [wt,mt]; push_cast; ring

theorem right_src (f:ℝ) (i j:Fin 5) :
    RR.RRstress f (join (.inr i)) (join (.inr j))=f^2/4*(if i=j then 1 else 0) := by
  rw [RR.signed_source]
  have wt : RR.orientWeight (join (.inr i))=1 :=
    (show ∀i:Fin 5,RR.orientWeight (join (.inr i))=1 by decide) i
  have mt : RR.frameMetric (join (.inr i)) (join (.inr j))=if i=j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [RR.frameMetric,RR.eta,join,Fin.ext_iff]
  simp [wt,mt]

theorem mixed_src (f:ℝ) (i j:Fin 5) :
    RR.RRstress f (join (.inl i)) (join (.inr j))=0 ∧
    RR.RRstress f (join (.inr j)) (join (.inl i))=0 := by
  have ne : join (.inl i)≠join (.inr j) :=
    (show ∀i j:Fin 5,join (.inl i)≠join (.inr j) by decide) i j
  simp [RR.signed_source,RR.frameMetric,ne,ne.symm]

theorem tensor_Einstein {L z:ℝ} (hL:0<L) (hz:0<z) (x:Four) (s:FiveSphere) (i j:FI) :
    tenRicci L z x s i j=RR.RRstress (4/L) (join i) (join j) := by
  unfold tenRicci; rw [trace_splits]; cases i with
  | inl i =>
    cases j with
    | inl j => simp only [position,adapted,ric_left,add_zero,left_src,(block_ricci hL hz x s i j).1]; ring
    | inr j => simp [adapted,ric_left,ric_right,(mixed_src (4/L) i j).1]
  | inr i =>
    cases j with
    | inl j => simp [adapted,ric_left,ric_right,(mixed_src (4/L) j i).2]
    | inr j => simp only [position,adapted,ric_left,zero_add,right_src,(block_ricci hL hz x s i j).2]; ring

#print axioms product_connection_curvature
#print axioms tensor_Einstein
end AdS5CFT4.Moduli.IIB
