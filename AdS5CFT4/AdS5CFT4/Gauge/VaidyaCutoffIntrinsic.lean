import AdS5CFT4.Gauge.VaidyaMetric
import AdS5CFT4.Moduli.D3BlackStress
/-! Fixed areal-radius timelike slice of AdS5-Vaidya. Its time-dependent
lapse is not silently treated as static: compute actual intrinsic
connection and Ricci, with only Γ^t_tt varying and exactly canceling all
intrinsic Ricci components. Curvature counterterms vanish for this
slice. Actual outward unit normal and extrinsic curvature follow. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya
open Real AdS5CFT4.Moduli.Black
open Ix Bx
def cutoffMetric (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a b:Bx):ℝ:=
  dynamicMetric L m t r (injectB a) (injectB b)
def cutoffInverse (L:ℝ) (m:ℝ→ℝ) (t r:ℝ):Bx→Bx→ℝ
  | .t,.t=> -1/f L (m t) r
  | .y i,.y j=>if i=j then L^2/r^2 else 0
  | _,_=>0
def cutD (p:ℝ→ℝ) (t:ℝ):Bx→ℝ
  | .t=>deriv p t
  | .y _=>deriv (fun _:ℝ=>p t) 0
def cutChristoffel (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (k a b:Bx):ℝ:=
  sum4 (fun p=>cutoffInverse L m t r k p/2*
    (cutD (fun s=>cutoffMetric L m s r p b) t a+
     cutD (fun s=>cutoffMetric L m s r p a) t b-
     cutD (fun s=>cutoffMetric L m s r a b) t p))
theorem cut_metric_derivative {L r t:ℝ} (hl:0<L) (hr:0<r) {m:ℝ→ℝ} {d:ℝ} (D:HasDerivAt m d t)
    (k a b:Bx):
    cutD (fun s=>cutoffMetric L m s r a b) t k=if k=.t ∧ a=.t ∧ b=.t then -fv L d r else 0:=by
  cases k <;>cases a <;>cases b <;>simp [cutD,cutoffMetric,dynamicMetric,metric,injectB,(f_v D hl hr).deriv]
  all_goals try split_ifs <;>simp
theorem cut_christoffel_actual {L r t:ℝ} (hl:0<L) (hr:0<r) {m:ℝ→ℝ} {d:ℝ} (D:HasDerivAt m d t)
    (k a b:Bx):
    cutChristoffel L m t r k a b=if k=.t ∧ a=.t ∧ b=.t then fv L d r/(2*f L (m t) r) else 0:=by
  unfold cutChristoffel
  simp_rw [cut_metric_derivative hl hr D]
  cases k <;>cases a <;>cases b <;>simp [sum4,cutoffInverse] <;>ring
def intrinsicRicci (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a b:Bx):ℝ:=
  sum4 (fun k=>cutD (fun s=>cutChristoffel L m s r k a b) t k-
    cutD (fun s=>cutChristoffel L m s r k a k) t b+
    sum4 (fun p=>cutChristoffel L m t r k k p*cutChristoffel L m t r p a b-
      cutChristoffel L m t r k b p*cutChristoffel L m t r p a k))
theorem actual_intrinsic_flat {L r t:ℝ} (hl:0<L) (hr:0<r) {m d:ℝ→ℝ} (D:∀s:ℝ,HasDerivAt m (d s) s)
    (a b:Bx):intrinsicRicci L m t r a b=0:=by
  unfold intrinsicRicci
  simp_rw [cut_christoffel_actual hl hr (D _)]
  cases a <;>cases b <;>simp [sum4,cutD]
def normal (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a:Ix):ℝ:=
  if a=Ix.r then 1/Real.sqrt (f L (m t) r) else 0
theorem normal_unit {L r t:ℝ} {m:ℝ→ℝ} (hf:0<f L (m t) r):
    sum5 (fun a=>sum5 (fun b=>dynamicInverse L m t r a b*normal L m t r a*normal L m t r b))=1:=by
  simp [sum5,dynamicInverse,inverse,normal]
  field_simp [(sqrt_pos.mpr hf).ne']
  nlinarith [sq_sqrt hf.le]
def cutK (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a b:Bx):ℝ:=
  coordD (fun s u=>normal L m s u (injectB b)) t r (injectB a)-
    sum5 (fun k=>actualConnection L m t r k (injectB a) (injectB b)*normal L m t r k)
theorem cutK_actual (L:ℝ) (m:ℝ→ℝ) (t r:ℝ) (a b:Bx):
    cutK L m t r a b= -actualConnection L m t r Ix.r (injectB a) (injectB b)/Real.sqrt (f L (m t) r):=by
  cases a <;>cases b <;>simp [cutK,coordD,normal,injectB,sum5] <;>ring
#print axioms actual_intrinsic_flat
#print axioms normal_unit
#print axioms cutK_actual
end AdS5CFT4.Gauge.Vaidya
