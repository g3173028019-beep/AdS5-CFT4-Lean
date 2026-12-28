import AdS5CFT4.Moduli.LLMDiskRearrangementEquality
import AdS5CFT4.Moduli.LLMDisplacementGeometry
/-! The sharp black disk scalar bound also applies to an integrable
soft occupation 0≤q≤1 of the same planar area. If q is positive
everywhere (as the true nonempty finite-N Bargmann sea), the gap is
strict at every fixed positive height, even though a large-N limit
can saturate it. No assignment of exact smooth supergravity data
is made to a fractional occupancy. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Rearrangement
open Real Set Metric MeasureTheory Filter

def softContrast(q:ℂ→ℝ)(w:ℂ)(y R:ℝ)(p:ℂ):ℝ:=(kernel w y p-rad y R)*q p

theorem soft_contrast_bound(q:ℂ→ℝ)(w p:ℂ){y R:ℝ}(hy:0<y)(hr:0≤R)
    (lo:0≤q p)(hi:q p≤1):
    softContrast q w y R p≤contrast (closedBall w R) w y R p:=by
  by_cases h:p∈closedBall w R
  · rw [softContrast,contrast,indicator_of_mem h]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (on_disk hy h)) hi
  · rw [softContrast,contrast,indicator_of_notMem h]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (outside_disk hy hr h).le) lo

theorem weighted_kernel_integrable {q:ℂ→ℝ}(qi:Integrable q)(q0:∀p,0≤q p)(q1:∀p,q p≤1)
    (w:ℂ){y:ℝ}(hy:0<y):Integrable (fun p=>kernel w y p*q p):=by
  apply (kernel_integrable w hy).mul_bdd qi.aestronglyMeasurable
  filter_upwards with p
  simpa [Real.norm_eq_abs,abs_of_nonneg (q0 p)] using q1 p

theorem soft_contrast_integrable {q:ℂ→ℝ}(qi:Integrable q)(q0:∀p,0≤q p)(q1:∀p,q p≤1)
    (w:ℂ){y R:ℝ}(hy:0<y):Integrable (softContrast q w y R):=by
  have E:softContrast q w y R=fun p=>kernel w y p*q p-rad y R*q p:=by
    funext p;unfold softContrast;ring
  rw [E]
  exact (weighted_kernel_integrable qi q0 q1 w hy).sub (qi.const_mul _)

theorem soft_contrast_integral {q:ℂ→ℝ}(qi:Integrable q)(q0:∀p,0≤q p)(q1:∀p,q p≤1)
    (w:ℂ){y R:ℝ}(hy:0<y):
    (∫p,softContrast q w y R p)=1/2-Displacement.softZ q w y-rad y R*(∫p,q p):=by
  simp_rw [softContrast,sub_mul]
  rw [integral_sub (weighted_kernel_integrable qi q0 q1 w hy) (qi.const_mul _),integral_const_mul]
  unfold Displacement.softZ kernel
  have C:=integral_sub_left_eq_self (fun p:ℂ=>K y (w-p)*q p) volume w
  change (∫p:ℂ,K y (w-(w-p))*q (w-p))=∫p:ℂ,K y (w-p)*q p at C
  simp_rw [show ∀p:ℂ,w-(w-p)=p by intro p;ring] at C
  rw [C]
  ring

theorem exterior_nonnull(w:ℂ){R:ℝ}(hr:0≤R):volume ((closedBall w R)ᶜ)≠0:=by
  apply (isClosed_closedBall.isOpen_compl.measure_pos volume _).ne'
  refine ⟨w+((R+1:ℝ):ℂ),?_⟩
  simp only [mem_compl_iff,mem_closedBall,dist_eq_norm,add_sub_cancel_left,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤R+1),not_le]
  linarith

theorem soft_strict_gap {q:ℂ→ℝ}(qi:Integrable q)(qpos:∀p,0<q p)(q1:∀p,q p≤1)
    (w:ℂ){y R:ℝ}(hy:0<y)(hr:0≤R)(area:(∫p,q p)=(volume (closedBall w R)).toReal):
    (y^2-R^2)/(2*(R^2+y^2))<Displacement.softZ q w y:=by
  let q0:∀p,0≤q p:=fun p=>(qpos p).le
  have iS:=soft_contrast_integrable qi q0 q1 w (R:=R) hy
  have iB:=contrast_integrable (D:=closedBall w R) measurableSet_closedBall measure_closedBall_lt_top.ne w (R:=R) hy
  have h(m:ℂ):softContrast q w y R m≤contrast (closedBall w R) w y R m:=soft_contrast_bound q w m hy hr (q0 m) (q1 m)
  have H:(∫p,softContrast q w y R p)<∫p,contrast (closedBall w R) w y R p:=by
    apply lt_of_le_of_ne (integral_mono iS iB h)
    intro e
    have E:softContrast q w y R=ᵐ[volume] contrast (closedBall w R) w y R:=
      (integral_eq_iff_of_ae_le iS iB (.of_forall h)).mp e
    have J:∀ᵐ p:ℂ ∂volume,p∈closedBall w R:=by
      filter_upwards [E] with p hp
      by_contra off
      have hn:softContrast q w y R p<0:=mul_neg_of_neg_of_pos (sub_neg.mpr (outside_disk hy hr off)) (qpos p)
      rw [contrast,indicator_of_notMem off] at hp
      linarith
    exact exterior_nonnull w hr (by simpa [ae_iff,Set.compl_def] using J)
  rw [soft_contrast_integral qi q0 q1 w hy,contrast_integral measurableSet_closedBall measure_closedBall_lt_top.ne w hy,
    exact_disk_value w hy hr,area] at H
  calc
    _=1/2-R^2/(R^2+y^2):=by field_simp;ring
    _<_:=by linarith

#print axioms soft_strict_gap
end AdS5CFT4.Moduli.LLM.Rearrangement
