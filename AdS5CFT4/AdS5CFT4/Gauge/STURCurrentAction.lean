import AdS5CFT4.Gauge.STURCurrentUV
import AdS5CFT4.Gauge.STURCurrentWork
import AdS5CFT4.Protected.BoundaryPhotonMetric
/-! Genuine paired Fourier curl at k=0, Euclidean frequency q>0.
Original coordinate order in the solved photon profile is (ζ,τ,x,y,w);
the STU metric is (τ,ζ,x,y,w). Use the literal permuted diagonal
inverse to contract the actual original field, not a fitted action. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrent
open Real Matrix Finset
open AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.STUSumRule
open AdS5CFT4.Protected.BoundaryPhoton
open scoped BigOperators

def inverseRow (Q:Charge)(M ζ:ℝ):Fin 5→ℝ :=
  let g:=Matrix.diagonal (fun i=>(diagMetric Q M ζ i)⁻¹)
  ![g 1 1,g 0 0,g 2 2,g 3 3,g 4 4]

theorem actual_curl_pair {q:ℝ}(hq:0<q)(p:Y)(hz:0<p 0)(w:Fin 5→ℝ):
    (∑m:Fin 5,∑n:Fin 5,w m*w n*‖field q p m n‖^2)=
      2*(w 0*w 2*(slope q (p 0))^2+w 1*w 2*q^2*(profile q (p 0))^2):=by
  simp_rw [actual_curl q hq p hz]
  norm_num [Fin.sum_univ_succ,partialProfile]
  have A:=partial0_norm q p
  have B:=partial1_norm q p
  norm_num [partialProfile] at A B
  rw [A,B]
  ring

def originalDensity (Q:Charge)(M G q:ℝ)(p:Y)(i:Fin 3):ℝ:=
  let ζ:=p 0
  let r:=(ζ*S (alpha Q) (beta Q M) (ζ^2))⁻¹
  let g:=Matrix.diagonal (diagMetric Q M ζ)
  let w:=inverseRow Q M ζ
  exp (-2*lX Q i r)*sqrt g.det/(64*π*G)*
    ∑m:Fin 5,∑n:Fin 5,w m*w n*‖field q p m n‖^2

def sourceDensity (Q:Charge)(M G q ζ u:ℝ)(i:Fin 3):ℝ:=
 (Wr Q M u i*(slope q ζ)^2+Wt Q M u i*q^2*(profile q ζ)^2)/(32*π*G*ζ)

theorem original_maxwell_action {Q:Charge}{M G q:ℝ}(hq:0<q)(p:Y)(zp:0<p 0)
    (sp:0<S (alpha Q) (beta Q M) ((p 0)^2))(qp:∀i,0≤Q i)(i:Fin 3)
    (TG:0<Utime Q M ((p 0)^2))(RG:0<Urad Q M ((p 0)^2))(XG:0<Uspace Q M ((p 0)^2)):
    originalDensity Q M G q p i=sourceDensity Q M G q (p 0) ((p 0)^2) i :=by
  have E:=true_metric_weight zp TG RG XG sp qp i
  dsimp only at E
  unfold originalDensity sourceDensity
  dsimp only
  rw [actual_curl_pair hq p zp]
  unfold inverseRow
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  linear_combination ((slope q (p 0))^2/(32*π*G))*E.1+
     (q^2*(profile q (p 0))^2/(32*π*G))*E.2

/-- For the UV-scaled weights u=e ζ², their true density variation
at e=0 at a fixed positive ζ is the previously integrated weight
tangent. This computation does not extend the deformed horizon
metric outside its exterior. -/
theorem actual_density_tangent (Q:Charge)(M G q ζ:ℝ)(zp:0<ζ)(i:Fin 3):
    HasDerivAt (fun e=>sourceDensity Q M G q ζ (e*ζ^2) i)
      (densityTangent G (a2 Q i) q ζ) 0:=by
  obtain ⟨r,t,R,T⟩:=actual_weight_jets Q M i
  have E:HasDerivAt (fun e:ℝ=>e*ζ^2) (ζ^2) 0:=by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (ζ^2)
  have P:=R.first.comp_of_eq 0 E (by simp)
  have V:=T.first.comp_of_eq 0 E (by simp)
  have D:=((P.mul_const ((slope q ζ)^2)).add ((V.mul_const (q^2)).mul_const ((profile q ζ)^2))).div_const (32*π*G*ζ)
  unfold sourceDensity densityTangent work
  convert D using 1
  · funext e;simp [Function.comp_def] <;>ring
  · by_cases g:G=0
    · simp [g]
    · field_simp [zp.ne',g,pi_ne_zero] <;>ring

#print axioms actual_curl_pair
#print axioms original_maxwell_action
#print axioms actual_density_tangent
end AdS5CFT4.Gauge.STURCurrent
