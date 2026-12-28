import AdS5CFT4.Moduli.D3VolumeBlackSphere
/-! Actual original radial Einstein row for a diagonal metric
with an independent temporal warp. This is the missing
contraction needed for the full nonextremal D3 exterior.
The geometric second derivative is kept distinct from a
formal set of polynomial radial equations. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp.BlackDiag
open Localized Ix Real Filter
open scoped Topology
def actualMixedDiag (S:ℝ→V)(C:ℝ→ℝ)(t:ℝ)(i:Ix):ℝ:=
    invDg (S t) i i*(radialRicci S t i i+angularRicci (S t) (C t) i i)
theorem actual_conn_radial_trace_jet {R t:ℝ}(ht:R<t){S D:ℝ→V}{DD:V}
    (dS:∀z>R,∀i,HasDerivAt (fun w=>S w i) (D z i) z)
    (dD:∀i,HasDerivAt (fun w=>D w i) (DD i) t)(k:Ix):
    HasDerivAt (fun z=>connection S z k r k) (DD k) t:=by
  apply (dD k).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with z hz
  rw [actual_connection (dS z hz),conn_radial,if_pos rfl]
theorem radial_first_pair {R t:ℝ}(ht:R<t){S D:ℝ→V}{DD:V}
    (dS:∀z>R,∀i,HasDerivAt (fun w=>S w i) (D z i) z)
    (dD:∀i,HasDerivAt (fun w=>D w i) (DD i) t):
    sum10 (fun k=>part k (fun z=>connection S z k r r) t-
      part r (fun z=>connection S z k r k) t)=DD r-sum10 DD:=by
  rw [sum10_sub]
  simp only [part,if_pos rfl]
  have row(k:Ix):deriv (fun z=>connection S z k r k) t=DD k:=
    (actual_conn_radial_trace_jet ht dS dD k).deriv
  simp_rw [row]
  have s:=sum_single (fun _=>deriv (fun z=>connection S z r r r) t) r
  have H:(sum10 fun k=>if k=r then deriv (fun z=>connection S z k r r) t else 0)=
    (sum10 fun k=>if r=k then deriv (fun z=>connection S z r r r) t else 0):=by
    apply sum10_congr
    intro k
    by_cases h:k=r
    · simp [h]
    · simp [h,Ne.symm h]
  rw [H,s,row r]
  simp
theorem radial_rr_product (S D:V):
    sum10 (fun k=>sum10 (fun l=>connCoeff S D k k l*connCoeff S D l r r))=
      sum10 D*D r:=by
  have R(k:Ix):sum10 (fun l=>connCoeff S D k k l*connCoeff S D l r r)=
    connCoeff S D k k r*D r:=by
    simp_rw [conn_radial S D _ r]
    have H:(sum10 fun l=>connCoeff S D k k l*(if l=r then D r else 0))=
      (sum10 fun l=>if r=l then connCoeff S D k k r*D r else 0):=by
      apply sum10_congr
      intro l
      by_cases h:l=r
      · simp [h]
      · simp [h,Ne.symm h]
    rw [H,sum_single]
  simp_rw [R]
  rw [sum10_mul_right,radial_trace]
theorem radial_rr_cross (S D:V):
    sum10 (fun k=>sum10 (fun l=>connCoeff S D k r l*connCoeff S D l r k))=
      sum10 (fun k=>(D k)^2):=by
  have R(k:Ix):sum10 (fun l=>connCoeff S D k r l*connCoeff S D l r k)=(D k)^2:=by
    simp_rw [conn_radial]
    have H:(sum10 fun l=>(if k=l then D l else 0)*(if l=k then D k else 0))=
      (sum10 fun l=>if k=l then (D k)^2 else 0):=by
      apply sum10_congr
      intro l
      by_cases h:k=l
      · subst l;simp [pow_two]
      · simp [h,Ne.symm h]
    rw [H,sum_single]
  simp_rw [R]
theorem actual_radial_rr_Ricci {R t:ℝ}(ht:R<t){S D:ℝ→V}{DD:V}
    (dS:∀z>R,∀i,HasDerivAt (fun w=>S w i) (D z i) z)
    (dD:∀i,HasDerivAt (fun w=>D w i) (DD i) t):
    radialRicci S t r r=DD r-sum10 DD+sum10 (D t)*D t r-sum10 (fun i=>(D t i)^2):=by
  unfold radialRicci
  rw [sum10_add,radial_first_pair ht dS dD]
  simp only [actual_connection (dS t ht),sum10_sub]
  rw [radial_rr_product,radial_rr_cross]
  ring
theorem actual_mixed_radial_row {R t:ℝ}(ht:R<t){S D:ℝ→V}{C:ℝ→ℝ}{DD:V}
    (dS:∀z>R,∀i,HasDerivAt (fun w=>S w i) (D z i) z)
    (dD:∀i,HasDerivAt (fun w=>D w i) (DD i) t)
    (hs:∀i:Fin 5,S t (s i)=C t):
    actualMixedDiag S C t r=
      (DD r-sum10 DD+sum10 (D t)*D t r-sum10 (fun i=>(D t i)^2))/E (S t r):=by
  unfold actualMixedDiag
  rw [actual_radial_rr_Ricci ht dS dD,angular_Ricci_match _ _ hs]
  simp [angularComponents,invDg,sig,div_eq_mul_inv]
  ring
theorem actual_mixed_external_row {R t:ℝ}(ht:R<t){S D:ℝ→V}{C:ℝ→ℝ}
    {dd:ℝ}(i:Fin 4)
    (dS:∀z>R,∀j,HasDerivAt (fun w=>S w j) (D z j) z)
    (dD:HasDerivAt (fun w=>D w (x i)) dd t)
    (hs:∀j:Fin 5,S t (s j)=C t):
    actualMixedDiag S C t (x i)=
      -(dd+(sum10 (D t)-2*D t r)*D t (x i))/E (S t r):=by
  unfold actualMixedDiag
  rw [actual_radial_Ricci_diag ht (by simp) dS dD,angular_Ricci_match _ _ hs]
  simp only [angularComponents,add_zero,invDg,if_pos rfl,if_true]
  have H:sig (x i)*sig (x i)=1:=sig_sq _
  field_simp [(Epos _).ne']
  linear_combination -(dd+(sum10 (D t)-2*D t r)*D t (x i))*H
#print axioms actual_mixed_radial_row
#print axioms actual_mixed_external_row
end AdS5CFT4.Moduli.VolumeWarp.BlackDiag
