import AdS5CFT4.Protected.TauKKQuarticJet
import AdS5CFT4.Gauge.TTTMetricJet
/-! Actual IIB axion-dilaton kinetic variation in the selected
Poincare TT polarization. The true four-dimensional boundary
matrix inverse and determinant come from the independent EH jet
calculation. The radial and S5 blocks are unchanged; their
contribution carries only the determinant, whose TT first jet
vanishes. No use of a lower-dimensional fitted cubic vertex. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauGraviton
open Real Complex Finset Matrix
open AdS5CFT4.Gauge.GravitonCubic
open AdS5CFT4.Protected.Tau
open scoped Classical ComplexConjugate

def pairC(H:M)(v w:I→ℂ):ℂ:=∑i:I,∑j:I,(H i j:ℂ)*v i*conj (w j)
def pairR(H:M)(v w:I→ℂ):ℝ:=(pairC H v w).re
lemma pairR_read(H:M)(v w:I→ℂ):
 pairR H v w=∑i:I,∑j:I,H i j*(v i*conj (w j)).re:=by
 unfold pairR pairC
 change Complex.reCLM (∑i:I,∑j:I,(H i j:ℂ)*v i*conj (w j))=_
 simp_rw [map_sum,mul_assoc,Complex.reCLM_apply,Complex.re_ofReal_mul]

lemma pairR_inverse_jet(H:M)(v w:I→ℂ):
 HasDerivAt (fun t=>pairR (inv H t) v w) (-pairR H v w) 0:=by
 have J(i j:I):HasDerivAt (fun t=>inv H t i j*(v i*conj (w j)).re)
   (-H i j*(v i*conj (w j)).re) 0:=(actual_inverse_jet H i j).mul_const _
 simp_rw [pairR_read]
 have A:=HasDerivAt.fun_sum (u:=univ) (fun i _=>HasDerivAt.fun_sum (u:=univ) (fun j _=>J i j))
 simp only [neg_mul,sum_neg_distrib] at A
 exact A

def actualDensity(P B D:ℝ)(H:M)(v w:I→ℂ)(t:ℝ):ℝ:=
 -2*P*(vol H t)*(B*pairR (inv H t) v w+D)

/-- The oriented bilinear scalar kinetic term. The prefactor B
contains the external inverse background metric and the unchanged
background 10d volume; D represents the literal radial+internal
bilinear, whose first variation is zero for this TT metric change. -/
theorem actual_metric_cubic(P B D:ℝ)(H:M)(h0:H.trace=0)(v w:I→ℂ):
 HasDerivAt (actualDensity P B D H v w) (2*P*B*pairR H v w) 0:=by
 have A:=volume_jet H
 rw [h0,zero_div] at A
 have E:=(((pairR_inverse_jet H v w).const_mul B).add_const D)
 have F:=(A.mul E).const_mul (-2*P)
 simp only [vol_zero,inv_zero,zero_mul,one_mul,zero_add] at F
 convert F using 1
 · funext t
   unfold actualDensity
   simp only [Pi.mul_apply]
   ring
 · ring

lemma pairC_scaled(H:M)(c:ℝ)(a b:ℂ)(v w:I→ℂ):
 pairC (c•H) (fun i=>a*v i) (fun i=>b*w i)=
 (c:ℂ)*a*conj b*pairC H v w:=by
 unfold pairC
 simp_rw [Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul,map_mul,mul_sum]
 apply sum_congr rfl
 intro i _
 apply sum_congr rfl
 intro j _
 ring

lemma real_polar_cross(H:M)(hs:∀i j,H i j=H j i)(v w:I→ℂ):
 pairR H (fun i=>v i+w i) (fun i=>v i+w i)-pairR H v v-pairR H w w=2*pairR H v w:=by
 have Hs:pairR H w v=pairR H v w:=by
   simp only [pairR_read]
   rw [sum_comm]
   apply sum_congr rfl;intro i _
   apply sum_congr rfl;intro j _
   rw [hs j i]
   simp [Complex.mul_re] <;> ring_nf <;> simp
 simp only [pairR_read,map_add,add_mul,mul_add,Complex.add_re,sum_add_distrib]
 rw [←pairR_read,←pairR_read,←pairR_read,←pairR_read,Hs]
 ring

#print axioms actual_metric_cubic
#print axioms pairC_scaled
#print axioms real_polar_cross
end AdS5CFT4.Protected.KK.ThreeForm.TauGraviton
