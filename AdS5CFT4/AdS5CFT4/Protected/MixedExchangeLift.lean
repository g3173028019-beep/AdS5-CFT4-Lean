import AdS5CFT4.Protected.ShadowStarTriangle
import AdS5CFT4.Protected.MixedKKScalarEquation
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi

/-! Flat auxiliary Newton representation of the selected (2,p)→p
AdS5 scalar exchange. Write p=m+2. Factoring the bulk field as
z^p times a radial function turns the KG operator into the flat
Laplacian in real dimension 2p+2, with 2p−2 auxiliary radial
coordinates. These are integration coordinates, NOT extra spacetime
or internal S5 dimensions. We construct the unimodular split with
the physical four boundary coordinates. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange
open Real MeasureTheory Set Finset
open AdS5CFT4.Protected.Witten
open scoped BigOperators

def charge(m:ℕ):ℕ:=m+2
def aux(m:ℕ):ℕ:=2*m+2
def total(m:ℕ):ℕ:=aux m+4
instance auxNonempty(m:ℕ):Nonempty (Fin (aux m)):=⟨⟨0,by unfold aux;omega⟩⟩
instance totalNonempty(m:ℕ):Nonempty (Fin (total m)):=⟨⟨0,by unfold total;omega⟩⟩

def index(m:ℕ):Fin (aux m)⊕Fin 4≃Fin (total m):=finSumFinEquiv

def joinM(m:ℕ):(E (aux m)×E 4)≃ᵐ E (total m):=
 (((MeasurableEquiv.toLp 2 (Fin (aux m)→ℝ)).symm.prodCongr (MeasurableEquiv.toLp 2 (Fin 4→ℝ)).symm).trans
   (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (aux m)⊕Fin 4=>ℝ)).symm).trans
 ((MeasurableEquiv.piCongrLeft (fun _ : Fin (total m)=>ℝ) (index m)).trans (MeasurableEquiv.toLp 2 (Fin (total m)→ℝ)))

theorem joinM_preserving(m:ℕ):MeasurePreserving (joinM m) ((volume:Measure (E (aux m))).prod volume) volume:=by
 unfold joinM
 exact ((PiLp.volume_preserving_toLp (Fin (total m))).comp
   (volume_measurePreserving_piCongrLeft (fun _:Fin (total m)=>ℝ) (index m))).comp
   ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _:Fin (aux m)⊕Fin 4=>ℝ)).comp
    ((PiLp.volume_preserving_ofLp (Fin (aux m))).prod (PiLp.volume_preserving_ofLp (Fin 4))))
lemma join_left(m:ℕ)(r:E (aux m))(u:E 4)(i:Fin (aux m)):joinM m (r,u) (index m (Sum.inl i))=r i:=by
 simp [joinM,MeasurableEquiv.piCongrLeft,MeasurableEquiv.sumPiEquivProdPi] <;>rfl
lemma join_right(m:ℕ)(r:E (aux m))(u:E 4)(i:Fin 4):joinM m (r,u) (index m (Sum.inr i))=u i:=by
 simp [joinM,MeasurableEquiv.piCongrLeft,MeasurableEquiv.sumPiEquivProdPi] <;>rfl

theorem actual_split_dist(m:ℕ)(r s:E (aux m))(u v:E 4):
 (dist (joinM m (r,u)) (joinM m (s,v)))^2=dist r s^2+dist u v^2:=by
 simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
 rw [←Equiv.sum_comp (index m) (fun i=>((joinM m (r,u)) i-(joinM m (s,v)) i)^2),Fintype.sum_sum_type]
 simp only [join_left,join_right]

def axisIdx(m:ℕ):Fin (aux m):=⟨0,by unfold aux;omega⟩
def lift(m:ℕ)(z:ℝ)(u:E 4):E (total m):=joinM m (EuclideanSpace.single (axisIdx m) z,u)
def axis(m:ℕ):E (aux m):=EuclideanSpace.single (axisIdx m) 1
lemma axis_norm(m:ℕ):‖axis m‖=1:=by simp [axis]
lemma lift_dist(m:ℕ)(z r:ℝ)(u v:E 4):dist (lift m z u) (lift m r v)^2=(z-r)^2+dist u v^2:=by
 unfold lift;rw [actual_split_dist];congr 1
 change ‖PiLp.single (β:=fun _:Fin (aux m)=>ℝ) 2 (axisIdx m) z-PiLp.single (β:=fun _:Fin (aux m)=>ℝ) 2 (axisIdx m) r‖^2=(z-r)^2
 rw [←PiLp.single_sub,PiLp.norm_single,Real.norm_eq_abs,sq_abs]
lemma lift_separate(m:ℕ)(z:ℝ)(hz:0<z)(u a:E 4):lift m z u≠lift m 0 a:=by
 intro H;have E:=lift_dist m z 0 u a;rw [H,dist_self] at E;nlinarith [sq_nonneg (dist u a)]
lemma boundary_distinct(m:ℕ){a b:E 4}(h:a≠b):lift m 0 a≠lift m 0 b:=by
 intro H;have E:=lift_dist m 0 0 a b;rw [H,dist_self] at E;nlinarith [sq_pos_of_pos (dist_pos.mpr h)]

#print axioms joinM_preserving
#print axioms actual_split_dist
end AdS5CFT4.Protected.Witten.MixedExchange
