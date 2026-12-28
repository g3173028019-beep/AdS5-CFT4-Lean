import AdS5CFT4.Protected.TauG3DiskScalar
import AdS5CFT4.Protected.IIBExternalKineticSplit

/-! Apply the actual charged disk identity to every original
increasing tensor slot in the 5+5 Lorentzian diagonal product
metric. The pointwise first τ variation of the genuine ten-
dimensional normalized G3 kinetic density is the unbarred metric
bilinear Re(conj v G·G), not Re(conj v |G|²). -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauCubic
open Complex Finset
open AdS5CFT4.Protected.Tau.Disk
open scoped Classical ComplexConjugate
abbrev RealSlots:=Slot→Slot→ℝ
abbrev ComplexSlots:=Slot→Slot→ℂ

def weight(a b:ℝ)(I J:Slot):ℝ:=
 if I.card+J.card=3 then timeSign I/((a^2)^I.card*(b^2)^J.card) else 0

def chargeSlots(x y:ℝ)(F H:RealSlots):ComplexSlots:=fun I J=>charge x y (F I J) (H I J)

def originalG3(a b x y:ℝ)(F H:RealSlots)(w:ℂ):ℝ:=
 ∑I:Slot,∑J:Slot,weight a b I J*original x y (F I J) (H I J) w

def metricBilinear(a b:ℝ)(G D:ComplexSlots):ℂ:=∑I:Slot,∑J:Slot,(weight a b I J:ℂ)*G I J*D I J

/-- Same metric weights as the original G3 norm, including both
external and internal inverse metrics and the Lorentz sign. -/
theorem original_read(a b x y:ℝ)(F H:RealSlots)(w:ℂ):
 originalG3 a b x y F H w=
 -metricNorm a b (fun I J=>(F I J:ℂ)-cayley x y w*(H I J:ℂ))/(2*(cayley x y w).im):=by
 unfold originalG3 metricNorm
 rw [←sum_neg_distrib,sum_div]
 apply sum_congr rfl
 intro I _
 rw [←sum_neg_distrib,sum_div]
 apply sum_congr rfl
 intro J _
 by_cases H:I.card+J.card=3
 · simp [weight,H,original]
   ring
 · simp [weight,H]

theorem actual_tensor_vertex(a b x:ℝ){y:ℝ}(hy:0<y)(F H:RealSlots)(v:ℂ):
 HasDerivAt (fun t:ℝ=>originalG3 a b x y F H ((t:ℂ)*v))
  (conj v*metricBilinear a b (chargeSlots x y F H) (chargeSlots x y F H)).re 0:=by
 have D(I J:Slot):HasDerivAt (fun t:ℝ=>weight a b I J*original x y (F I J) (H I J) ((t:ℂ)*v))
   (weight a b I J*(conj v*(charge x y (F I J) (H I J))^2).re) 0:=
  (actual_charged_vertex x hy (F I J) (H I J) v).const_mul _
 have M:=HasDerivAt.sum (u:=univ) (fun I:Slot=>fun _=>HasDerivAt.sum (u:=univ) (fun J:Slot=>fun _=>D I J))
 convert M using 1
 · funext t
   simp [originalG3,Finset.sum_apply]
 · unfold metricBilinear chargeSlots
   rw [mul_sum,Complex.re_sum]
   apply sum_congr rfl
   intro I _
   rw [mul_sum,Complex.re_sum]
   apply sum_congr rfl
   intro J _
   simp [pow_two,Complex.mul_re,Complex.mul_im]
   ring

#print axioms original_read
#print axioms actual_tensor_vertex
end AdS5CFT4.Protected.KK.ThreeForm.TauCubic
