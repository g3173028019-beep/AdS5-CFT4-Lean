import AdS5CFT4.Perturbative.OctagonShiftedFermi
/-! Exact odd moments reflected across the Fermi surface.
All split integrals are genuinely absolutely convergent; this
is not a formal Sommerfeld expansion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real Set Filter MeasureTheory
open scoped Topology Interval

def plusPoly(k:ℕ)(h v:ℝ):ℝ:=(h+v)^k*logistic v
def minusPoly(k:ℕ)(h v:ℝ):ℝ:=(h-v)^k*logistic v

theorem plusPoly_eq(k:ℕ)(h v:ℝ):plusPoly k h v=shiftedMom k h (v+h):=by
  unfold plusPoly shiftedMom
  rw [add_sub_cancel_right,add_comm v h]

theorem minusPoly_eq(k:ℕ)(h v:ℝ)(K:Odd k):minusPoly k h v= -shiftedMom k (-h) (v+(-h)):=by
  unfold minusPoly shiftedMom
  rw [show v+(-h)-(-h)=v by ring,show h-v= -(v+-h) by ring,K.neg_pow]
  ring

theorem plusPoly_L1(k:ℕ)(h:ℝ)(H:0≤h):IntegrableOn (plusPoly k h) (Ioi 0):=by
  have A:IntegrableOn (shiftedMom k h) (Ioi (0+h)):=
    (shiftedMom_L1 k h).mono_set (Ioi_subset_Ioi (by simpa using H))
  apply ((translation_Ioi_L1 (shiftedMom k h) 0 h).mp A).congr
  filter_upwards with x
  exact (plusPoly_eq k h x).symm

theorem minusPoly_tail(k:ℕ)(h:ℝ)(K:Odd k):
    IntegrableOn (minusPoly k h) (Ioi h):=by
  have A:IntegrableOn (shiftedMom k (-h)) (Ioi (h+(-h))):=by
    simpa using shiftedMom_L1 k (-h)
  apply (((translation_Ioi_L1 (shiftedMom k (-h)) h (-h)).mp A).neg).congr
  filter_upwards with x
  exact (minusPoly_eq k h x K).symm

theorem minusPoly_L1(k:ℕ)(h:ℝ)(H:0≤h)(K:Odd k):IntegrableOn (minusPoly k h) (Ioi 0):=by
  have C:Continuous (minusPoly k h):=
    ((continuous_const.sub continuous_id).pow k).mul logistic_cont
  rw [←Ioc_union_Ioi_eq_Ioi H]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le H).mp (C.intervalIntegrable 0 h)).union
    (minusPoly_tail k h K)

theorem shift_plus_tail(k:ℕ)(h:ℝ):
    (∫x in Ioi h,shiftedMom k h x)=(∫v in Ioi 0,plusPoly k h v):=by
  have A:=translation_Ioi (shiftedMom k h) 0 h
  rw [zero_add] at A
  rw [A]
  exact setIntegral_congr_fun measurableSet_Ioi fun v _=>(plusPoly_eq k h v).symm

theorem shift_minus_tail(k:ℕ)(h:ℝ)(K:Odd k):
    (∫v in Ioi h,minusPoly k h v)= -shiftedInt k (-h):=by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun v _=>minusPoly_eq k h v K),integral_neg]
  have A:=translation_Ioi (shiftedMom k (-h)) h (-h)
  rw [add_neg_cancel] at A
  unfold shiftedInt
  rw [A]

theorem shift_lower(k:ℕ)(h:ℝ)(H:0≤h):
    (∫x in 0..h,shiftedMom k h x)=h^(k+1)/(k+1:ℝ)-(∫v in 0..h,minusPoly k h v):=by
  have A:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=h)
    (shiftedMom k h) h
  rw [sub_self,sub_zero] at A
  rw [←A]
  have E:(fun v:ℝ=>shiftedMom k h (h-v))=fun v=>(h-v)^k-minusPoly k h v:=by
    funext v
    unfold shiftedMom minusPoly
    rw [show h-v-h= -v by ring,logistic_flip]
    ring
  have C:Continuous (fun v:ℝ=>(h-v)^k):=(continuous_const.sub continuous_id).pow k
  have D:Continuous (minusPoly k h):=C.mul logistic_cont
  rw [E,intervalIntegral.integral_sub (C.intervalIntegrable 0 h) (D.intervalIntegrable 0 h)]
  have B:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=h) (fun x:ℝ=>x^k) h
  rw [sub_self,sub_zero,integral_pow] at B
  simpa using congrArg (fun z:ℝ=>z-(∫v in 0..h,minusPoly k h v)) B

theorem odd_reflection(k:ℕ)(h:ℝ)(H:0≤h)(K:Odd k):
    shiftedInt k h+shiftedInt k (-h)=h^(k+1)/(k+1:ℝ)+
      ∫v in Ioi 0,plusPoly k h v-minusPoly k h v:=by
  have A:=split_halfline (shiftedMom k h) h H (shiftedMom_L1 k h)
  rw [shift_lower k h H,shift_plus_tail] at A
  have B:=split_halfline (minusPoly k h) h H (minusPoly_L1 k h H K)
  rw [shift_minus_tail k h K] at B
  rw [integral_sub (plusPoly_L1 k h H) (minusPoly_L1 k h H K)]
  unfold shiftedInt at B ⊢
  linarith

#print axioms odd_reflection
end AdS5CFT4.Perturbative.Octagon
