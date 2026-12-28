import AdS5CFT4.Protected.ContactAllPositions
import Mathlib.Analysis.MeanInequalities

/-! # Actual equal-weight four-boundary contact diagram on Euclidean AdS₅
An elementary AM–GM comparison controls the four-leg density by four independently
integrable three-leg diagrams of dimensions 4Δ/3. Thus the primary D-function
exists in the strict physical range Δ>1 for any separated insertions; in
particular a bare D₂₂₂₂ is integrable despite the Δ=2 BF *external-source*
subtlety. This is a tree-level scalar contact term, not the full IIB answer. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four
open Real MeasureTheory Set Filter Metric
open scoped Topology
abbrev E4 := E 4
def density (d : ℝ) (x y w v : E4) (P : Point 4) := P.1^(-(5:ℝ))*
  Kraw d P.1 P.2 x*Kraw d P.1 P.2 y*Kraw d P.1 P.2 w*Kraw d P.1 P.2 v
def D (d : ℝ) (x y w v : E4) := ∫ P,density d x y w v P ∂(halfSpace 4)

def separated (x y w v : E4) := x≠y ∧ x≠w ∧ x≠v ∧ y≠w ∧ y≠v ∧ w≠v

private def tr (d : ℝ) (hd : 1<d) : Data 4 := ⟨2*d/3,2*d/3,2*d/3,by linarith,
  by linarith,by linarith,by norm_num;linarith⟩

private lemma amgm {a b c e : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (he : 0<e) :
    a^3*b^3*c^3*e^3 ≤ ((a*b*c)^4+(a*b*e)^4+(a*c*e)^4+(b*c*e)^4)/4 := by
  have rr (x : ℝ) (hx : 0≤x) : (x^4)^(1/4:ℝ)=x := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hx];norm_num
  have q : (0:ℝ)≤1/4:=by norm_num
  have h := Real.geom_mean_le_arith_mean4_weighted (w₁:=1/4) (w₂:=1/4) (w₃:=1/4) (w₄:=1/4)
    (p₁:=(a*b*c)^4) (p₂:=(a*b*e)^4) (p₃:=(a*c*e)^4) (p₄:=(b*c*e)^4)
    q q q q (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num)
  rw [rr _ (by positivity),rr _ (by positivity),rr _ (by positivity),rr _ (by positivity)] at h
  linarith only [h]

private lemma kern_pow (l : ℕ) (d : ℝ) {z : ℝ} (hz : 0<z) (x y : E4) :
    (Kraw (d/3) z x y)^l=Kraw (d/3*l) z x y := by
  rw [Kraw,Kraw,←rpow_natCast,←Real.rpow_mul (by positivity)]

theorem integrable_four {d : ℝ} (hd : 1<d) {x y w v : E4} (h : separated x y w v) :
    Integrable (density d x y w v) (halfSpace 4) := by
  rcases h with ⟨hxy,hxw,hxv,hyw,hyv,hwv⟩
  let q := tr d hd
  have A : q.a=d/3*4 := by dsimp [q,tr,Data.a];ring
  have B : q.b=d/3*4 := A
  have C : q.c=d/3*4 := A
  have H := (((full_integrable q hxy hyw hxw).add (full_integrable q hxy hyv hxv)).add
    (full_integrable q hxw hwv hxv)).add (full_integrable q hyw hwv hyv)
  apply (H.div_const 4).mono' (by unfold density Kraw;fun_prop)
  have hZ : ∀ᵐ Z : Point 4 ∂(halfSpace 4),0<Z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
  filter_upwards [hZ] with P hz
  have pos (s : E4) (e : ℝ) : 0<Kraw e P.1 P.2 s := by unfold Kraw;positivity
  have m := amgm (pos x (d/3)) (pos y (d/3)) (pos w (d/3)) (pos v (d/3))
  simp only [mul_pow,kern_pow _ d hz] at m
  norm_num only [Nat.cast_ofNat] at m
  rw [show d/3*3=d by ring] at m
  have vol : 0<(P.1)^(-(5:ℝ)):=rpow_pos_of_pos hz _
  apply (le_of_eq _).trans (le_trans (mul_le_mul_of_nonneg_left m vol.le) _)
  · have hp := mul_pos (mul_pos (mul_pos (mul_pos vol (pos x d)) (pos y d)) (pos w d)) (pos v d)
    dsimp [density];rw [abs_of_pos hp];ring
  · change _≤(fullDensity q x y w P+fullDensity q x y v P+fullDensity q x w v P+fullDensity q y w v P)/4
    unfold fullDensity
    rw [A,B,C]
    norm_num;ring_nf;exact le_rfl

theorem density_pos (d : ℝ) (x y w v : E4) {P : Point 4} (hz : 0<P.1) :
    0<density d x y w v P := by unfold density Kraw;positivity

theorem four_pos {d : ℝ} (hd : 1<d) {x y w v : E4} (h : separated x y w v) :
    0<D d x y w v := by
  have hZ : ∀ᵐ Z : Point 4 ∂(halfSpace 4),0<Z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
  have hp := hZ.mono (fun Z hz => density_pos d x y w v hz)
  have hh : (halfSpace 4) ≠ 0 := by
    intro e
    have m := congrArg (fun μ : Measure (Point 4)=>μ ((Ioo (1:ℝ) 2) ×ˢ (ball (0:E4) 1))) e
    change (halfSpace 4) ((Ioo (1:ℝ) 2) ×ˢ (ball (0:E4) 1))=0 at m
    rw [halfSpace,Measure.prod_prod,rayMeasure,Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left (show Ioo (1:ℝ) 2 ⊆ Ioi 0 from fun _ ht=>by exact lt_trans zero_lt_one ht.1)] at m
    exact (mul_ne_zero ((isOpen_Ioo.measure_pos _ ⟨3/2,by norm_num,by norm_num⟩).ne')
      ((Metric.isOpen_ball.measure_pos _ ⟨0,by simp⟩).ne')) m
  unfold D
  have hs := integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h=>h.le) (integrable_four hd h)
  apply hs.mpr
  have full : Function.support (density d x y w v) =ᵐ[halfSpace 4] univ :=
    hp.mono fun z hh => by simp [Function.mem_support,hh.ne']
  rw [measure_congr full];exact Measure.measure_univ_pos.mpr hh

end AdS5CFT4.Protected.Witten.Contact.Four
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.four_pos
