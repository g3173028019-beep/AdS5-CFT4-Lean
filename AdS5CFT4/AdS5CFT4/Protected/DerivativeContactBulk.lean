import AdS5CFT4.Protected.DerivativeContactKernel
import AdS5CFT4.Protected.FourSchwingerD

/-! # Absolute convergence and Wick rotation-free Schwinger insertion for ∇K·∇K
The differentiated legs are b and e, the two upper-right positions in the
nested pair of Schwinger variables. Every factor of d and every bulk power z
comes from the differentiated scalar legs. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Derivative
open Real MeasureTheory Set Filter

def eta (b e:E4) (P:Point 4) := dist b e^2*(P.1/den P b)*(P.1/den P e)
def corr (d:ℝ) (a b c e:E4) (P:Point 4) := eta b e P*density d a b c e P
def vertex (d:ℝ) (a b c e:E4) (P:Point 4) :=
  P.1^(-(5:ℝ))*Kraw d P.1 P.2 a*Kraw d P.1 P.2 c*dot d d P.1 P.2 b e

theorem positive_height : ∀ᵐ P:Point 4 ∂halfSpace 4,0<P.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)

lemma eta_pos {b e:E4} (h:b≠e) {P:Point 4} (hz:0<P.1) : 0<eta b e P := by
  have hp := dist_pos.mpr h;unfold eta den;positivity

lemma eta_le (b e:E4) {P:Point 4} (hz:0<P.1) : eta b e P≤1 := by
  simpa only [eta,den,add_comm (P.1^2)] using pair_bound hz P.2 b e

theorem corr_integrable {d:ℝ} (hd:1<d) {a b c e:E4} (h:separated a b c e) :
    Integrable (corr d a b c e) (halfSpace 4) := by
  apply (integrable_four hd h).mono' (by unfold corr eta den density Kraw;fun_prop)
  filter_upwards [positive_height] with P hz
  have A:0<eta b e P:=eta_pos h.2.2.2.2.1 hz
  have B:=density_pos d a b c e hz
  rw [corr,Real.norm_eq_abs,abs_of_pos (mul_pos A B)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (eta_le b e hz) B.le

theorem vertex_eq (d:ℝ) (a b c e:E4) {P:Point 4} (hz:0<P.1) :
    vertex d a b c e P=d^2*(density d a b c e P-2*corr d a b c e P) := by
  have leg (v:E4) : Kraw (d+1) P.1 P.2 v=Kraw d P.1 P.2 v*(P.1/den P v) := by
    rw [Kraw,Kraw,rpow_add_one (by positivity : P.1/(dist P.2 v^2+P.1^2)≠0),den,add_comm]
  rw [vertex,dot_identity hz,leg,leg,corr,eta,density];ring

theorem integrated_vertex {d:ℝ} (hd:1<d) {a b c e:E4} (h:separated a b c e) :
    (∫ P,vertex d a b c e P ∂halfSpace 4)=d^2*(D d a b c e-2*∫ P,corr d a b c e P ∂halfSpace 4) := by
  rw [integral_congr_ae (positive_height.mono (fun _ hz=>vertex_eq d a b c e hz)),integral_const_mul,
    integral_sub (integrable_four hd h) ((corr_integrable hd h).const_mul 2),integral_const_mul,D]

lemma aux_moment {d A:ℝ} (hd:0<d) (hA:0<A) :
    (∫ t,t*aux d A t ∂rayMeasure)=(d/A)*(∫ t,aux d A t ∂rayMeasure) := by
  have eq : (fun t=>t*aux d A t) =ᵐ[rayMeasure] aux (d+1) A :=
    (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).mono (fun t ht=>by
      change 0<t at ht;dsimp only;unfold aux;rw [add_sub_cancel_right,←mul_assoc,mul_comm t,rpow_sub_one ht.ne',div_mul_cancel₀ _ ht.ne'])
  rw [integral_congr_ae eq,aux_int (by linarith) hA,aux_int hd hA,Gamma_add_one hd.ne',
    show -(d+1)= -d-1 by ring,rpow_sub_one hA.ne'];ring

lemma pair_moment {d A B:ℝ} (hd:0<d) (hA:0<A) (hB:0<B) :
    (∫ t:Pair,t.2*pairAux d A B t ∂pairs)=(d/B)*∫ t,pairAux d A B t ∂pairs := by
  have eq (t:Pair) : t.2*pairAux d A B t=aux d A t.1*(t.2*aux d B t.2) := by unfold pairAux;ring
  simp_rw [eq];rw [integral_prod_mul (aux d A) (fun x=>x*aux d B x),aux_moment hd hB,
    pair_int hd hA hB,aux_int hd hA,aux_int hd hB];ring

def insertion (d:ℝ) (a b c e:E4) (P:Point 4) (t:Params) :=
  (dist b e^2*P.1^2/d^2)*(t.1.2*t.2.2)*joint d a b c e P t

theorem insert_legs {d:ℝ} (hd:0<d) (a b c e:E4) {P:Point 4} (hz:0<P.1) :
    (∫ t,insertion d a b c e P t ∂rays)=Gamma d^4*corr d a b c e P := by
  have hh (u:E4) : 0<den P u := by unfold den;positivity
  have eq (t:Params) : insertion d a b c e P t=
      (dist b e^2*P.1^2/d^2*P.1^(4*d-5))*((t.1.2*pairAux d (den P a) (den P b) t.1)*
      (t.2.2*pairAux d (den P c) (den P e) t.2)) := by unfold insertion joint;ring
  simp_rw [eq];rw [integral_const_mul,integral_prod_mul (fun p:Pair=>p.2*pairAux d (den P a) (den P b) p)
    (fun p:Pair=>p.2*pairAux d (den P c) (den P e) p),pair_moment hd (hh a) (hh b),
    pair_moment hd (hh c) (hh e)]
  have fixed := fixed_bulk hd a b c e hz
  unfold joint at fixed
  rw [integral_const_mul,integral_prod_mul (pairAux _ _ _) (pairAux _ _ _)] at fixed
  rw [corr,eta, mul_left_comm (Gamma d^4) _,←fixed]
  field_simp [hd.ne',(hh b).ne',(hh e).ne'] <;> ring

theorem abs_insertion {d:ℝ} (hd:1<d) {a b c e:E4} (h:separated a b c e) :
    Integrable (Function.uncurry (insertion d a b c e)) ((halfSpace 4).prod rays) := by
  have hd0:0<d:=by linarith
  have hp:=dist_pos.mpr h.2.2.2.2.1
  have g:=Gamma_pos_of_pos hd0
  have m:Measurable (Function.uncurry (insertion d a b c e)):=by unfold Function.uncurry insertion joint pairAux aux den;fun_prop
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [positive_height] with P hz
    apply Integrable.of_integral_ne_zero
    change (∫ t,insertion d a b c e P t ∂rays)≠0
    rw [insert_legs hd0 a b c e hz,corr]
    exact (mul_pos (pow_pos g _) (mul_pos (eta_pos h.2.2.2.2.1 hz) (density_pos d a b c e hz))).ne'
  · apply ((corr_integrable hd h).const_mul (Gamma d^4)).congr
    filter_upwards [positive_height] with P hz
    rw [←insert_legs hd0 a b c e hz]
    apply integral_congr_ae
    filter_upwards [rays_active] with t ht
    obtain ⟨h1,h2,h3,h4⟩:=ht
    change insertion d a b c e P t=‖insertion d a b c e P t‖
    rw [Real.norm_eq_abs,abs_of_nonneg];unfold insertion joint pairAux aux;positivity

end AdS5CFT4.Protected.Witten.Contact.Four.Derivative
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.Derivative.abs_insertion
