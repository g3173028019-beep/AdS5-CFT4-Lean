import AdS5CFT4.Gauge.RCurrentOPEStationary
/-! Selected static temporal Euclidean source, distinct tensor
polarization of the same spatial-momentum current. In the Euclidean
convention A_τ, both radial inverse-metric factors cancel the black
factor whereas the spatial curl has f⁻¹. Sign relative to a real
Lorentzian chemical-potential source is not inferred by this lemma. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentOPE
open Real Complex Matrix Finset Filter Set MeasureTheory
open AdS5CFT4.Protected.BoundaryPhoton
open scoped Topology BigOperators

def temporalPotential(q:ℝ)(p:Y)(i:Ix):ℂ:=if i=4 then potential q p 2 else 0
def temporalCurl(q:ℝ)(p:Y)(m n:Ix):ℂ:=
  coordinatePartial (fun x=>temporalPotential q x n) p m-coordinatePartial (fun x=>temporalPotential q x m) p n

theorem actual_temporal_jet {q:ℝ}(hq:0<q)(p:Y)(hz:0<p 0)(m i:Ix):
    HasDerivAt (fun t=>temporalPotential q (step p m t) i) (if i=4 then partialProfile q p m else 0) 0:=by
  by_cases hi:i=4
  · subst i
    simpa [temporalPotential] using actual_potential_jet q hq p hz m (2:Ix)
  · simpa [temporalPotential,hi] using hasDerivAt_const (0:ℝ) (0:ℂ)

theorem actual_temporal_curl {q:ℝ}(hq:0<q)(p:Y)(hz:0<p 0)(m n:Ix):
    temporalCurl q p m n=(if n=4 then partialProfile q p m else 0)-(if m=4 then partialProfile q p n else 0):=by
  unfold temporalCurl coordinatePartial
  rw [(actual_temporal_jet hq p hz m n).deriv,(actual_temporal_jet hq p hz n m).deriv]

def temporalDensity(L g e q:ℝ)(p:Y):ℝ:=
  blackVolume L e (p 0)/(4*g^2)*∑m:Ix,∑n:Ix,
    blackInv L e (p 0) m m*blackInv L e (p 0) n n*‖temporalCurl q p m n‖^2

theorem actual_temporal_density {L g e q:ℝ}(hl:0<L)(hg:0<g)(hq:0<q)(p:Y)(hz:0<p 0)
    (hb:0<black e (p 0)):
    temporalDensity L g e q p=L/(2*g^2)*((slope q (p 0))^2+q^2*(profile q (p 0))^2/black e (p 0))/(p 0):=by
  unfold temporalDensity
  rw [black_volume hl hz hb]
  simp_rw [actual_temporal_curl hq p hz]
  norm_num [blackInv,Matrix.diagonal_apply_eq,Fin.sum_univ_succ,partialProfile]
  have H:=partial0_norm q p
  have K:=partial1_norm q p
  norm_num [partialProfile] at H K
  rw [H,K]
  field_simp [hl.ne',hg.ne',hz.ne',hb.ne'] <;>ring

def temporalTangent(L g q z:ℝ):ℝ:=L/(2*g^2)*temporalWork q z
def temporalResponse(L g q:ℝ):ℝ:=2*∫z in Ioi (0:ℝ),temporalTangent L g q z

theorem actual_temporal_tangent {L g q:ℝ}(hl:0<L)(hg:0<g)(hq:0<q)(p:Y)(hz:0<p 0):
    HasDerivAt (fun e=>temporalDensity L g e q p) (temporalTangent L g q (p 0)) 0:=by
  have D:HasDerivAt (fun e=>black e (p 0)) (-((p 0)^4)) 0:=by
    unfold black
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ((p 0)^4)).const_sub 1
  have A:=((D.inv (by simp [black])).const_mul (q^2*(profile q (p 0))^2)).const_add
    ((slope q (p 0))^2)
  have E:HasDerivAt (fun e=> L/(2*g^2)*((slope q (p 0))^2+
      q^2*(profile q (p 0))^2/(black e (p 0)))/(p 0)) (temporalTangent L g q (p 0)) 0:=by
    convert (A.const_mul (L/(2*g^2))).div_const (p 0) using 1
    · funext e;simp only [Pi.inv_apply];ring
    · unfold temporalTangent temporalWork black;norm_num;field_simp [hg.ne',hz.ne'] <;>ring
  apply E.congr_of_eventuallyEq
  have C:ContinuousAt (fun e:ℝ=>black e (p 0)) 0:=D.continuousAt
  filter_upwards [C.tendsto.eventually (Ioi_mem_nhds (by simp [black] :0<black 0 (p 0)))] with e he
  exact actual_temporal_density hl hg hq p hz he

theorem true_temporal_response {L g q:ℝ}(hq:0<q):
    IntegrableOn (temporalTangent L g q) (Ioi (0:ℝ)) ∧
    temporalResponse L g q=(L/g^2)*(8/5)/q^2:=by
  refine ⟨(temporal_moment hq).1.const_mul _,?_⟩
  unfold temporalResponse temporalTangent
  rw [integral_const_mul,(temporal_moment hq).2]
  ring
#print axioms actual_temporal_jet
#print axioms actual_temporal_density
#print axioms actual_temporal_tangent
#print axioms true_temporal_response
end AdS5CFT4.Gauge.RCurrentOPE
