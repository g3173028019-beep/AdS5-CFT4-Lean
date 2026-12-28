import AdS5CFT4.Moduli.LocalizedTTInternalMass
/-! Independent direct-Ricci route: exponential deformation of the
static factor via three genuine real log-warps. The actual mixed radial
Ricci is computed from the original Christoffel expression, with no
linearized Einstein identity assumed. Angular terms absent from this
radial row have explicit zero cross derivatives: g_rr and g_rt are
angular independent, while Γ^i_ri is c′ δ. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Localized Localized.Ix Real Filter
open scoped BigOperators Topology

def warpMetric(a0 b0 c0:ℝ):Idx→Idx→ℝ
  | v,v=>exp (2*a0)
  | r,r=>exp (2*b0)
  | a i,a j=>δ i j*exp (2*c0)
  | _,_=>0
def warpInverse(a0 b0 c0:ℝ):Idx→Idx→ℝ
  | v,v=>(exp (2*a0))⁻¹
  | r,r=>(exp (2*b0))⁻¹
  | a i,a j=>δ i j/(exp (2*c0))
  | _,_=>0
def warpFull(a0 b0 c0:ℝ)(y:Ang 3):Idx→Idx→ℝ
  | a i,a j=>exp (2*c0)*graphMetric y i j
  | i,j=>warpMetric a0 b0 c0 i j
theorem warp_origin(a0 b0 c0:ℝ)(i j:Idx):
    warpFull a0 b0 c0 0 i j=warpMetric a0 b0 c0 i j:=by
  cases i<;>cases j<;>simp [warpFull,warpMetric,graphMetric,ysq]<;>ring
theorem warp_angular_jet(a0 b0 c0:ℝ)(k:Fin 3)(i j:Idx):
    HasDerivAt (fun t=>warpFull a0 b0 c0 (ypath (0:Ang 3) k t) i j) 0 0:=by
  cases i<;>cases j<;>simp only [warpFull]
  all_goals first | exact hasDerivAt_const _ _ | skip
  rename_i i j
  apply ((graphMetric_jet (y:=(0:Ang 3)) (by simp [ysq]) k i j).const_mul (exp (2*c0))).congr_deriv
  rw [(graph_origin i j k).2,mul_zero]

def warpMetricD(a0 b0 c0 da db dc:ℝ):Idx→Idx→ℝ
  | v,v=>2*da*exp (2*a0)
  | r,r=>2*db*exp (2*b0)
  | a i,a j=>δ i j*2*dc*exp (2*c0)
  | _,_=>0
theorem warp_metric_jet {A B C:ℝ→ℝ}{u da db dc:ℝ}
    (dA:HasDerivAt A da u)(dB:HasDerivAt B db u)(dC:HasDerivAt C dc u)(i j:Idx):
    HasDerivAt (fun t=>warpMetric (A t) (B t) (C t) i j)
      (warpMetricD (A u) (B u) (C u) da db dc i j) u:=by
  have ea:HasDerivAt (fun t=>exp (2*A t)) (2*da*exp (2*A u)) u:=by
    convert (dA.const_mul 2).exp using 1 <;>ring
  have eb:HasDerivAt (fun t=>exp (2*B t)) (2*db*exp (2*B u)) u:=by
    convert (dB.const_mul 2).exp using 1 <;>ring
  have ec:HasDerivAt (fun t=>exp (2*C t)) (2*dc*exp (2*C u)) u:=by
    convert (dC.const_mul 2).exp using 1 <;>ring
  cases i<;>cases j<;>simp only [warpMetric,warpMetricD]
  · exact ea
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact eb
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · apply (ec.const_mul _).congr_deriv
    ring

def warpGamma(a0 b0 c0 da db dc:ℝ):Idx→Idx→Idx→ℝ
  | v,r,v|v,v,r=>da
  | r,v,v=>-exp (2*a0)/exp (2*b0)*da
  | r,r,r=>db
  | r,a i,a j=>-exp (2*c0)/exp (2*b0)*dc*δ i j
  | a i,r,a j|a i,a j,r=>δ i j*dc
  | _,_,_=>0
def warpConnection(A B C:ℝ→ℝ)(u:ℝ)(k i j:Idx):ℝ:=
  sumIx (fun p=>warpInverse (A u) (B u) (C u) k p/2*(
    partialR i (fun t=>warpMetric (A t) (B t) (C t) p j) u+
    partialR j (fun t=>warpMetric (A t) (B t) (C t) p i) u-
    partialR p (fun t=>warpMetric (A t) (B t) (C t) i j) u))
theorem warp_actual_connection {A B C:ℝ→ℝ}{u da db dc:ℝ}
    (dA:HasDerivAt A da u)(dB:HasDerivAt B db u)(dC:HasDerivAt C dc u)(k i j:Idx):
    warpConnection A B C u k i j=warpGamma (A u) (B u) (C u) da db dc k i j:=by
  unfold warpConnection partialR
  have e(i j:Idx):deriv (fun t=>warpMetric (A t) (B t) (C t) i j) u=
     warpMetricD (A u) (B u) (C u) da db dc i j:=(warp_metric_jet dA dB dC i j).deriv
  simp only [e]
  cases k<;>cases i<;>cases j<;>simp [sumIx,warpGamma,warpInverse,warpMetricD,δ,
    ite_mul,mul_ite,ite_div,Finset.sum_ite_eq,Finset.sum_ite_eq']
  all_goals try split_ifs
  all_goals try simp_all
  all_goals field_simp <;>ring

/-- Full radial Ricci contraction. For a round graph the actual angular
Γ^i_rr is identically zero, Γ^i_rj=c′δᵢⱼ, so using radial-only partial
in the first term and true ∂_r in the second makes no flat-sphere
assumption for this particular row. -/
def warpRicciRR(A B C:ℝ→ℝ)(u:ℝ):ℝ:=
  sumIx (fun i=>partialR i (fun t=>warpConnection A B C t i r r) u-
     deriv (fun t=>warpConnection A B C t i i r) u+
     sumIx (fun j=>warpConnection A B C u i i j*warpConnection A B C u j r r-
       warpConnection A B C u i r j*warpConnection A B C u j i r))
def warpRicciMixedRR(A B C:ℝ→ℝ)(u:ℝ):ℝ:=
  (exp (2*B u))⁻¹*warpRicciRR A B C u
def warpRadialExpression (b da db dc dda ddc:ℝ):ℝ:=
  -(exp (2*b))⁻¹*(dda+3*ddc+da^2+3*dc^2-db*(da+3*dc))

theorem warp_true_radial_Ricci {H u:ℝ}(hu:H<u){A B C Ap Bp Cp:ℝ→ℝ}{dda ddb ddc:ℝ}
    (jA:∀t>H,HasDerivAt A (Ap t) t)(jB:∀t>H,HasDerivAt B (Bp t) t)
    (jC:∀t>H,HasDerivAt C (Cp t) t)
    (ddA:HasDerivAt Ap dda u)(ddB:HasDerivAt Bp ddb u)(ddC:HasDerivAt Cp ddc u):
    warpRicciMixedRR A B C u=warpRadialExpression (B u) (Ap u) (Bp u) (Cp u) dda ddc:=by
  have e1:(fun t=>warpConnection A B C t v v r)=ᶠ[𝓝 u] Ap:=by
    filter_upwards [lt_mem_nhds hu] with t ht
    rw [warp_actual_connection (jA t ht) (jB t ht) (jC t ht)]
    rfl
  have e2(i:Fin 3):(fun t=>warpConnection A B C t (a i) (a i) r)=ᶠ[𝓝 u] Cp:=by
    filter_upwards [lt_mem_nhds hu] with t ht
    rw [warp_actual_connection (jA t ht) (jB t ht) (jC t ht)]
    simp [warpGamma,δ]
  have e3(i:Fin 3):deriv (fun t=>warpConnection A B C t (a i) (a i) r) u=ddc:=(e2 i).deriv_eq.trans ddC.deriv
  unfold warpRicciMixedRR warpRicciRR partialR warpRadialExpression
  simp only [warp_actual_connection (jA u hu) (jB u hu) (jC u hu),sumIx]
  simp [warpGamma,e1.deriv_eq,ddA.deriv,e3,δ,Finset.sum_const,
    ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  ring
#print axioms warp_actual_connection
#print axioms warp_true_radial_Ricci
end AdS5CFT4.Moduli.Localized.GL
