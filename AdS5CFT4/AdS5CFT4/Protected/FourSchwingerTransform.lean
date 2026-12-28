import AdS5CFT4.Protected.FourPointD
import Mathlib.MeasureTheory.Integral.Gamma

/-! # Schwinger transform of the actual four-point contact diagram
Four independent positive length variables are introduced by the Gamma integral;
the joint parameter/bulk integrand is genuinely L¹, and the two orders of
integration are proved equal. This is prior to the Mellin contour, not a
postulate that a contact has constant Mellin amplitude. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four
open Real MeasureTheory Set Filter
abbrev Pair := ℝ×ℝ
abbrev Params := Pair×Pair
abbrev pairs : Measure Pair := rayMeasure.prod rayMeasure
abbrev rays : Measure Params := pairs.prod pairs
def active (t : Params) := 0<t.1.1∧0<t.1.2∧0<t.2.1∧0<t.2.2

theorem rays_active : ∀ᵐ t:Params ∂rays, active t := by
  have h : ∀ᵐ r : ℝ ∂rayMeasure,0<r := ae_restrict_mem measurableSet_Ioi
  have H : ∀ᵐ p:Pair ∂pairs,0<p.1∧0<p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae H,Measure.quasiMeasurePreserving_snd.ae H]
    with p hp hq using ⟨hp.1,hp.2,hq.1,hq.2⟩

def den (P : Point 4) (x : E4) := P.1^2+dist P.2 x^2
def aux (d D t : ℝ) := t^(d-1)*exp (-(D*t))
def pairAux (d A B : ℝ) (t : Pair) := aux d A t.1*aux d B t.2
def joint (d : ℝ) (x y w v : E4) (P : Point 4) (t : Params) :=
  P.1^(4*d-5)*(pairAux d (den P x) (den P y) t.1*pairAux d (den P w) (den P v) t.2)

lemma aux_int {d D : ℝ} (hd : 0<d) (hD : 0<D) : (∫ t,aux d D t ∂rayMeasure)=D^(-d)*Gamma d := by
  unfold aux
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hd hD,Real.rpow_neg hD.le,one_div, Real.inv_rpow hD.le]

lemma pair_int {d A B : ℝ} (hd : 0<d) (hA : 0<A) (hB : 0<B) :
    (∫ t,pairAux d A B t ∂pairs)=(A^(-d)*Gamma d)*(B^(-d)*Gamma d) := by
  exact (integral_prod_mul (aux d A) (aux d B)).trans (by rw [aux_int hd hA,aux_int hd hB])

lemma fixed_bulk {d : ℝ} (hd : 0<d) (x y w v : E4) {P : Point 4} (hz : 0<P.1) :
    (∫ t,joint d x y w v P t ∂rays)=Gamma d^4*density d x y w v P := by
  have hh (u:E4) : 0<den P u := by unfold den;positivity
  unfold joint;rw [integral_const_mul,integral_prod_mul (pairAux _ _ _) (pairAux _ _ _),
    pair_int hd (hh x) (hh y),pair_int hd (hh w) (hh v)]
  have leg' (s:E4) : Kraw d P.1 P.2 s=P.1^d*(den P s)^(-d) := by
    rw [Kraw,den,add_comm (P.1^2),div_rpow hz.le (by positivity),Real.rpow_neg (by positivity),div_eq_mul_inv]
  have h : P.1^(4*d-5)=P.1^(-(5:ℝ))*(P.1^d)^4 := by
    rw [←rpow_natCast,←rpow_mul hz.le,←rpow_add hz];congr 1;norm_num;ring
  rw [density,leg' x,leg' y,leg' w,leg' v,h];ring

lemma absolute_joint {d : ℝ} (hd : 1<d) {x y w v : E4} (h : separated x y w v) :
    Integrable (Function.uncurry (joint d x y w v)) ((halfSpace 4).prod rays) := by
  have hz : ∀ᵐ P : Point 4 ∂(halfSpace 4),0<P.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
  have h0 : 0<d:=by linarith
  have g := Gamma_pos_of_pos h0
  apply positive_fubini
  · unfold Function.uncurry joint pairAux aux den;fun_prop
  · filter_upwards [hz] with P hP
    filter_upwards [rays_active] with t ht
    rcases ht with ⟨a,b,c,e⟩
    unfold joint pairAux aux;positivity
  · filter_upwards [hz] with P hP
    rw [fixed_bulk h0 x y w v hP];exact mul_pos (pow_pos g _) (density_pos d x y w v hP)
  · have eq : (∫ P,(∫ t,joint d x y w v P t ∂rays) ∂(halfSpace 4))=Gamma d^4*D d x y w v := by
      rw [D,←integral_const_mul];apply integral_congr_ae
      filter_upwards [hz] with P hP using fixed_bulk h0 x y w v hP
    rw [eq];exact mul_pos (pow_pos g _) (four_pos hd h)

theorem swap_to_parameters {d : ℝ} (hd : 1<d) {x y w v : E4} (h : separated x y w v) :
    Gamma d^4*D d x y w v=∫ t,(∫ P,joint d x y w v P t ∂(halfSpace 4)) ∂rays := by
  rw [←integral_integral_swap (absolute_joint hd h),D,←integral_const_mul]
  apply integral_congr_ae
  have hz : ∀ᵐ P : Point 4 ∂(halfSpace 4),0<P.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
  filter_upwards [hz] with P hP using (fixed_bulk (by linarith : 0<d) x y w v hP).symm

end AdS5CFT4.Protected.Witten.Contact.Four
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.swap_to_parameters
