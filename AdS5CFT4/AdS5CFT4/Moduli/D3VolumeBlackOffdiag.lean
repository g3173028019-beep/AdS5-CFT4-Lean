import AdS5CFT4.Moduli.D3VolumeBlackRadialRow
/-! Offdiagonal terms in the original ten-dimensional Ricci
tensor. A separate temporal warp does not authorize an
assumption of diagonal Einstein equations: all mixed radial,
temporal, spatial, and internal entries must actually vanish.
Prove the zero by the literal connection support identities.
-/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp.BlackDiag
open Localized Ix Real Filter
open scoped Topology
theorem conn_trace_off (S D:V){i:Ix}(hi:i≠r)(k:Ix):connCoeff S D k k i=0:=by
  by_cases e:k=r
  · subst k
    rw [conn_radial];simp [hi,Ne.symm hi]
  · rw [conn_nonradial S D e hi]
    simp [e]
theorem conn_off_radial_output (S D:V){i j:Ix}(h:i≠j):connCoeff S D r i j=0:=by
  by_cases hi:i=r
  · subst i;rw [conn_radial];simp [h]
  · by_cases hj:j=r
    · subst j
      rw [conn_symm S D r i r,conn_radial]
      simp [hi,Ne.symm hi]
    · rw [conn_nonradial S D hi hj]
      simp [h]
theorem actual_offdiag_deriv1 {R t:ℝ}(ht:R<t){S D:ℝ→V}{i j:Ix}(h:i≠j)
    (dS:∀z>R,∀i,HasDerivAt (fun w=>S w i) (D z i) z):
    deriv (fun z=>connection S z r i j) t=0:=by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with z hz
  rw [actual_connection (dS z hz),conn_off_radial_output _ _ h]
theorem actual_offdiag_deriv2 {R t:ℝ}(ht:R<t){S D:ℝ→V}{i:Ix}(hi:i≠r)(k:Ix)
    (dS:∀z>R,∀i,HasDerivAt (fun w=>S w i) (D z i) z):
    deriv (fun z=>connection S z k i k) t=0:=by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with z hz
  rw [actual_connection (dS z hz),conn_symm _ _ k i k,conn_trace_off _ _ hi]
theorem offdiag_product(S D:V){i j:Ix}(h:i≠j)(k l:Ix):
    connCoeff S D k k l*connCoeff S D l i j=0:=by
  by_cases hl:l=r
  · subst l;rw [conn_off_radial_output _ _ h,mul_zero]
  · rw [conn_trace_off _ _ hl,zero_mul]
theorem offdiag_cross(S D:V){i j:Ix}(h:i≠j)(k l:Ix):
    connCoeff S D k j l*connCoeff S D l i k=0:=by
  by_cases hj:j=r
  · subst j
    rw [conn_radial]
    by_cases hk:k=l
    · subst l
      rw [conn_symm S D k i k,conn_trace_off _ _ h,mul_zero]
    · simp [hk]
  · by_cases hi:i=r
    · subst i
      rw [conn_radial]
      by_cases hk:l=k
      · subst l
        rw [conn_symm S D k j k,conn_trace_off _ _ hj,zero_mul]
      · simp [hk]
    · by_cases hk:k=r
      · subst k
        rw [conn_symm S D l i r,conn_radial]
        by_cases hl:l=i
        · subst l
          rw [conn_nonradial S D hj hi];simp [h,Ne.symm h]
        · simp [hl]
      · by_cases hl:l=r
        · subst l
          rw [conn_symm S D k j r,conn_radial]
          by_cases hk':k=j
          · subst k
            rw [conn_nonradial S D hi hj];simp [h]
          · simp [hk']
        · rw [conn_nonradial S D hj hl]
          simp [hk]
theorem actual_offdiag_radial {R t:ℝ}(ht:R<t){S D:ℝ→V}{i j:Ix}(h:i≠j)
    (dS:∀z>R,∀i,HasDerivAt (fun w=>S w i) (D z i) z):
    radialRicci S t i j=0:=by
  have f(k:Ix):part k (fun z=>connection S z k i j) t=0:=by
    unfold part
    by_cases e:k=r
    · subst k
      simp [actual_offdiag_deriv1 ht h dS]
    · simp [e]
  have g(k:Ix):part j (fun z=>connection S z k i k) t=0:=by
    unfold part
    by_cases e:j=r
    · subst j; simp [actual_offdiag_deriv2 ht h k dS]
    · simp [e]
  unfold radialRicci
  simp_rw [f,g,actual_connection (dS t ht),offdiag_product _ _ h,offdiag_cross _ _ h,sub_self]
  simp [sum10]
def actualMixedAll (S:ℝ→V)(C:ℝ→ℝ)(t:ℝ)(i j:Ix):ℝ:=
    sum10 (fun k=>invDg (S t) i k*(radialRicci S t k j+angularRicci (S t) (C t) k j))
theorem actual_all_collapse (S:ℝ→V)(C:ℝ→ℝ)(t:ℝ)(i j:Ix):
    actualMixedAll S C t i j=invDg (S t) i i*(radialRicci S t i j+angularRicci (S t) (C t) i j):=by
  unfold actualMixedAll
  have h(k:Ix):invDg (S t) i k*(radialRicci S t k j+angularRicci (S t) (C t) k j)=
      if i=k then invDg (S t) i i*(radialRicci S t i j+angularRicci (S t) (C t) i j) else 0:=by
    by_cases e:i=k
    · subst k;simp
    · simp [invDg,e]
  rw [show (sum10 fun k=>invDg (S t) i k*(radialRicci S t k j+angularRicci (S t) (C t) k j))=
      (sum10 fun k=>if i=k then invDg (S t) i i*(radialRicci S t i j+angularRicci (S t) (C t) i j) else 0) from sum10_congr h]
  exact sum_single _ _
theorem actual_all_diag (S:ℝ→V)(C:ℝ→ℝ)(t:ℝ)(i:Ix):
    actualMixedAll S C t i i=actualMixedDiag S C t i:=actual_all_collapse S C t i i
theorem angular_offdiag {i j:Ix}(h:i≠j):angularComponents i j=0:=by
  cases i<;>cases j<;>simp [angularComponents,δ] at *
  exact h
theorem actual_all_offdiag {R t:ℝ}(ht:R<t){S D:ℝ→V}{C:ℝ→ℝ}{i j:Ix}(h:i≠j)
    (dS:∀z>R,∀i,HasDerivAt (fun w=>S w i) (D z i) z)
    (hs:∀k:Fin 5,S t (s k)=C t):
    actualMixedAll S C t i j=0:=by
  rw [actual_all_collapse,actual_offdiag_radial ht h dS,angular_Ricci_match _ _ hs,angular_offdiag h]
  ring
#print axioms actual_offdiag_radial
#print axioms actual_all_offdiag
end AdS5CFT4.Moduli.VolumeWarp.BlackDiag
