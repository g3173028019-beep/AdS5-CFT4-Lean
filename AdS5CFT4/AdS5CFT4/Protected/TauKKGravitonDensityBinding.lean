import AdS5CFT4.Protected.TauKKGravitonMetric
/-! Bind the scalar matrix polarization to the exact original real
Cayley kinetic jet. The four TT directions are the only varying
metric block in this selected Poincare perturbation. Radial and
sphere jets have a fixed bilinear contraction, with no assumed
zero value. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauGraviton
open Complex Real Finset Matrix
open AdS5CFT4.Gauge.GravitonCubic
open AdS5CFT4.Protected.Tau
open AdS5CFT4.Protected.Tau.Disk
open scoped Classical ComplexConjugate

lemma pairR_original(H:M)(v:I→ℂ):pairR H v v=jetPair H v:=by
 rw [pairR_read]
 unfold jetPair contract reJet imJet
 simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add,mul_add,
  sum_add_distrib]
 ring

def actualBlock{r:ℕ}(B:ℝ)(H:M)(t:ℝ)(K:Metric r):Metric (4+r):=
 Fin.addCases (fun i=>Fin.addCases (fun j=>B*inv H t i j) (fun _=>0))
  (fun i=>Fin.addCases (fun _=>0) (K i))

lemma original_contract{r:ℕ}(B:ℝ)(H:M)(t:ℝ)(K:Metric r)(v w:I→ℝ)(u z:Fin r→ℝ):
 contract (actualBlock B H t K) (Fin.addCases v u) (Fin.addCases w z)=
 B*contract (inv H t) v w+contract K u z:=by
 unfold actualBlock contract
 simp only [Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,zero_mul,mul_zero,add_zero,zero_add,sum_const_zero]
 simp_rw [mul_assoc,←mul_sum]

lemma actual_jet_read{r:ℕ}(B:ℝ)(H:M)(t:ℝ)(K:Metric r)(v:I→ℂ)(u:Fin r→ℂ):
 jetPair (actualBlock B H t K) (Fin.addCases v u)=B*pairR (inv H t) v v+jetPair K u:=by
 unfold jetPair
 have A:reJet (Fin.addCases v u)=Fin.addCases (reJet v) (reJet u):=by
   funext i;induction i using Fin.addCases <;>simp [reJet]
 have C:imJet (Fin.addCases v u)=Fin.addCases (imJet v) (imJet u):=by
   funext i;induction i using Fin.addCases <;>simp [imJet]
 rw [A,C,original_contract,original_contract,pairR_original]
 simp only [jetPair]
 ring

def actualOriginalDensity{r:ℕ}(P B:ℝ)(H:M)(K:Metric r)(v:I→ℂ)(u:Fin r→ℂ)(t:ℝ):ℝ:=
 -2*P*vol H t*jetPair (actualBlock B H t K) (Fin.addCases v u)

theorem original_density_jet{r:ℕ}(P B:ℝ)(H:M)(K:Metric r)(h0:H.trace=0)(v:I→ℂ)(u:Fin r→ℂ):
 HasDerivAt (actualOriginalDensity P B H K v u) (2*P*B*pairR H v v) 0:=by
 have E:actualOriginalDensity P B H K v u=actualDensity P B (jetPair K u) H v v:=by
  funext t;unfold actualOriginalDensity actualDensity
  rw [actual_jet_read]
 rw [E]
 exact actual_metric_cubic P B _ H h0 v v

theorem original_mixed_density_jet{r:ℕ}(P B:ℝ)(H:M)(K:Metric r)(h0:H.trace=0)
 (hs:∀i j,H i j=H j i)(v w:I→ℂ)(u z:Fin r→ℂ):
 HasDerivAt (fun t=>actualOriginalDensity P B H K (fun i=>v i+w i) (fun i=>u i+z i) t-
  actualOriginalDensity P B H K v u t-actualOriginalDensity P B H K w z t)
 (4*P*B*pairR H v w) 0:=by
 have E:=((original_density_jet P B H K h0 (fun i=>v i+w i) (fun i=>u i+z i)).sub
    (original_density_jet P B H K h0 v u)).sub (original_density_jet P B H K h0 w z)
 have J:=real_polar_cross H hs v w
 exact E.congr_deriv (by linarith only [congrArg (fun z:ℝ=>2*P*B*z) J])

#print axioms original_density_jet
#print axioms original_mixed_density_jet
end AdS5CFT4.Protected.KK.ThreeForm.TauGraviton
