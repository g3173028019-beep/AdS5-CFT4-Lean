import AdS5CFT4.Protected.EinsteinShearWard
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.PolarCoord
/-! # Actual BF tensor source with two boundary coordinates left unresolved
Use four literal Cartesian coordinates, with a pair of boundary insertions
at the same transverse location but arbitrary two active spectator
coordinates. The plane density is not inferred from a bulk Green solution. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearSlice
open Real Set Filter MeasureTheory Contact EinsteinShear
abbrev Plane:=ℝ×ℝ
def pack (v p:Plane):E4:=WithLp.toLp 2 ![v.1,v.2,p.1,p.2]
def d2 (v a:Plane):=(v.1-a.1)^2+(v.2-a.2)^2
def n2 (v:Plane):=v.1^2+v.2^2
lemma dist4 (v p a b:Plane):dist (pack v p) (pack a b)^2=d2 v a+d2 p b:=by
  simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
  simp [pack,d2,Fin.sum_univ_four];ring
private def three: (ℝ×Plane) ≃ᵐ (Fin 3→ℝ):=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _:Fin 2=>ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℝ) 0).symm
def pair:(Plane×Plane)≃ᵐ E4:=
  (MeasurableEquiv.prodAssoc : (Plane×Plane)≃ᵐ (ℝ×ℝ×Plane)).trans
   (((MeasurableEquiv.refl ℝ).prodCongr three).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _:Fin 4=>ℝ) 0).symm.trans (MeasurableEquiv.toLp 2 (Fin 4→ℝ))))
private lemma three_mp:MeasurePreserving three:=by
  apply (volume_preserving_piFinSuccAbove (fun _:Fin 3=>ℝ) 0).symm.comp
  exact (MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _:Fin 2=>ℝ)).symm
lemma pair_mp:MeasurePreserving pair:=by
  unfold pair;rw [Measure.volume_eq_prod Plane Plane,Measure.volume_eq_prod ℝ ℝ]
  simp only [MeasurableEquiv.coe_trans]
  have z:MeasurePreserving (fun q:ℝ×ℝ×Plane=>(q.1,three q.2)) ((volume:Measure ℝ).prod ((volume:Measure ℝ).prod volume)) ((volume:Measure ℝ).prod volume):=
    (MeasurePreserving.id volume).prod three_mp
  exact (((PiLp.volume_preserving_toLp (Fin 4)).comp
    (volume_preserving_piFinSuccAbove (fun _:Fin 4=>ℝ) 0).symm).comp z).comp
    (measurePreserving_prodAssoc (volume:Measure ℝ) (volume:Measure ℝ) (volume:Measure Plane))
lemma pair_eval (v p:Plane):pair (v,p)=pack v p:=by ext i;fin_cases i <;> rfl

def numerator (a b v:Plane):=(v.1-a.1)*(v.2-b.2)+(v.2-a.2)*(v.1-b.1)
def density (a b:Plane) (w:ℝ) (v:Plane):=16*BF.normC^2*numerator a b v/((w+d2 v a)^3*(w+d2 v b)^3)
def spec (a b:Plane) (w:ℝ):=∫ v,density a b w v
def actual (z:ℝ) (a b x p:Plane):=∫ v:Plane,
    (gradLeg 0 z (pack v p) (pack a x)*gradLeg 1 z (pack v p) (pack b x)+
     gradLeg 1 z (pack v p) (pack a x)*gradLeg 0 z (pack v p) (pack b x))/z^3

theorem radial_slice {z:ℝ} (hz:0<z) (a b x p:Plane):
    actual z a b x p=z*spec a b (z^2+d2 p x):=by
  unfold actual spec;rw [←integral_const_mul];apply integral_congr_ae
  filter_upwards with v
  simp only [gradient hz,den,dist4,density,numerator]
  have A:0<z^2+d2 p x+d2 v a:=by unfold d2;positivity
  have B:0<z^2+d2 p x+d2 v b:=by unfold d2;positivity
  have E (v a p x:Plane):z^2+(d2 v a+d2 p x)=z^2+d2 p x+d2 v a:=by ring
  simp_rw [E];change _=_
  change ((-4*BF.normC*z^2*(v.1-a.1)/(z^2+d2 p x+d2 v a)^3)*(-4*BF.normC*z^2*(v.2-b.2)/(z^2+d2 p x+d2 v b)^3)+
    (-4*BF.normC*z^2*(v.2-a.2)/(z^2+d2 p x+d2 v a)^3)*(-4*BF.normC*z^2*(v.1-b.1)/(z^2+d2 p x+d2 v b)^3))/z^3=_
  field_simp [hz.ne',A.ne',B.ne'] <;> ring

theorem true_plane_total {z:ℝ} (hz:0<z) (a b x:Plane):
    (∫ p,actual z a b x p)=source 0 1 (pack a x) (pack b x) z:=by
  let f:=fun u:E4=>(gradLeg 0 z u (pack a x)*gradLeg 1 z u (pack b x)+gradLeg 1 z u (pack a x)*gradLeg 0 z u (pack b x))/z^3
  have e (u:E4):f u=(16*BF.normC^2*z)*(core z 0 1 (pack a x) (pack b x) u+core z 1 0 (pack a x) (pack b x) u):=by
    unfold f;simp only [gradient hz,core,num];have A:=den_pos hz u (pack a x);have B:=den_pos hz u (pack b x)
    field_simp [hz.ne',A.ne',B.ne'] <;> ring
  have G:Integrable f:=by simp_rw [funext e];exact ((coreL1 hz _ _ _ _).add (coreL1 hz _ _ _ _)).const_mul _
  have H:Integrable (fun p:Plane×Plane=>f (pair p)):= (pair_mp.integrable_comp_emb pair.measurableEmbedding).2 G
  change _=∫ u,f u
  rw [←pair_mp.integral_comp' f,Measure.volume_eq_prod Plane Plane,integral_prod_symm _ H]
  unfold actual;simp_rw [pair_eval];rfl
end AdS5CFT4.Protected.Witten.ShearSlice
#print axioms AdS5CFT4.Protected.Witten.ShearSlice.true_plane_total
