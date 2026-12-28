import AdS5CFT4.Moduli.D3VolumeBlackDiagonal
/-! Actual radial Ricci of a selected nonradial diagonal entry
with arbitrary separate time warp. Contract the original
Christoffel components using the actual sparsity selection
rules rather than compute a symbolic ten-by-ten array. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp.BlackDiag
open Localized Ix Real Filter
open scoped Topology
def radialRicci (S:ℝ→V)(t:ℝ)(i j:Ix):ℝ:=
    sum10 (fun k=>part k (fun z=>connection S z k i j) t-
      part j (fun z=>connection S z k i k) t+
      sum10 (fun l=>connection S t k k l*connection S t l i j-
        connection S t k j l*connection S t l i k))
def Ccoef (S D:V)(i:Ix):ℝ:=-sig i*(E (S i)/E (S r)*D i)
theorem conn_diag_nonradial (S D:V){i:Ix}(hi:i≠r)(k:Ix):
    connCoeff S D k i i=if k=r then Ccoef S D i else 0:=by
  rw [conn_nonradial S D hi hi]
  unfold Ccoef
  by_cases h:k=r <;>simp [h] <;>ring
theorem radial_product_trace (S D:V){i:Ix}(hi:i≠r):
    sum10 (fun k=>sum10 (fun l=>connCoeff S D k k l*connCoeff S D l i i))=
      sum10 D*Ccoef S D i:=by
  have row(k:Ix):sum10 (fun l=>connCoeff S D k k l*connCoeff S D l i i)=
      connCoeff S D k k r*Ccoef S D i:=by
    have e(l:Ix):connCoeff S D k k l*connCoeff S D l i i=
        if r=l then connCoeff S D k k l*Ccoef S D i else 0:=by
      rw [conn_diag_nonradial S D hi]
      by_cases hl:l=r
      · subst l;simp
      · simp [hl,Ne.symm hl]
    simp_rw [e]
    exact sum_single _ _
  simp_rw [row]
  rw [sum10_mul_right,radial_trace]
theorem radial_cross_row (S D:V){i:Ix}(hi:i≠r)(k l:Ix):
    connCoeff S D k i l*connCoeff S D l i k=
      (if k=i∧l=r then D i*Ccoef S D i else 0)+
      (if k=r∧l=i then Ccoef S D i*D i else 0):=by
  by_cases hk:k=r
  · subst k
    by_cases hl:l=r
    · subst l
      rw [conn_symm S D r i r,conn_radial]
      simp [hi,Ne.symm hi]
    · rw [conn_nonradial S D hi hl,conn_symm S D l i r,conn_radial]
      by_cases e:l=i
      · subst l;simp [hi,Ne.symm hi,Ccoef];ring
      · simp [e,Ne.symm e,hi,Ne.symm hi]
  · by_cases hl:l=r
    · subst l
      rw [conn_symm S D k i r,conn_radial,conn_nonradial S D hi hk]
      by_cases e:k=i
      · subst k;simp [hi,Ne.symm hi,Ccoef];ring
      · simp [e,Ne.symm e,hi,Ne.symm hi]
    · rw [conn_nonradial S D hi hl,conn_nonradial S D hi hk]
      simp [hk,hl]
theorem radial_cross_trace (S D:V){i:Ix}(hi:i≠r):
    sum10 (fun k=>sum10 (fun l=>connCoeff S D k i l*connCoeff S D l i k))=
      2*Ccoef S D i*D i:=by
  have row(k:Ix):sum10 (fun l=>
      (if k=i∧l=r then D i*Ccoef S D i else 0)+
      (if k=r∧l=i then Ccoef S D i*D i else 0))=
      (if k=i then D i*Ccoef S D i else 0)+(if k=r then Ccoef S D i*D i else 0):=by
    rw [sum10_add]
    congr 1
    · by_cases hk:k=i
      · simp only [hk,true_and,if_true]
        simpa [eq_comm] using sum_single (fun _=>D i*Ccoef S D i) r
      · simp [hk,sum10]
    · by_cases hk:k=r
      · simp only [hk,true_and,if_true]
        simpa [eq_comm] using sum_single (fun _=>Ccoef S D i*D i) i
      · simp [hk,sum10]
  simp_rw [radial_cross_row S D hi,row]
  rw [sum10_add]
  have A:=sum_single (fun _=>D i*Ccoef S D i) i
  have B:=sum_single (fun _=>Ccoef S D i*D i) r
  rw [show (sum10 fun k=>if k=i then D i*Ccoef S D i else 0)=D i*Ccoef S D i by simpa [eq_comm] using A,
    show (sum10 fun k=>if k=r then Ccoef S D i*D i else 0)=Ccoef S D i*D i by simpa [eq_comm] using B]
  ring
theorem actual_radial_deriv {R t:ℝ}(ht:R<t){S D:ℝ→V}{i:Ix}(hi:i≠r){ddi:ℝ}
    (dS:∀z>R,∀j,HasDerivAt (fun s=>S s j) (D z j) z)
    (dD:HasDerivAt (fun z=>D z i) ddi t):
    HasDerivAt (fun z=>connection S z r i i)
      (-sig i*(E (S t i)/E (S t r)*(ddi+2*(D t i-D t r)*D t i))) t:=by
  have eq:(fun z=>connection S z r i i)=ᶠ[𝓝 t] (fun z=>Ccoef (S z) (D z) i):=by
    filter_upwards [lt_mem_nhds ht] with z hz
    rw [actual_connection (dS z hz),conn_diag_nonradial _ _ hi,if_pos rfl]
  have J:HasDerivAt (fun z=>E (S z i)/E (S z r)*D z i)
      (E (S t i)/E (S t r)*(ddi+2*(D t i-D t r)*D t i)) t:=
    ratioE_jet (dS t ht i) (dS t ht r) dD
  have H:HasDerivAt (fun z=>Ccoef (S z) (D z) i) _ t:=J.const_mul (-sig i)
  exact H.congr_of_eventuallyEq eq
theorem actual_radial_Ricci_diag {R t:ℝ}(ht:R<t){S D:ℝ→V}{i:Ix}(hi:i≠r){ddi:ℝ}
    (dS:∀z>R,∀j,HasDerivAt (fun s=>S s j) (D z j) z)
    (dD:HasDerivAt (fun z=>D z i) ddi t):
    radialRicci S t i i= -sig i*E (S t i)/E (S t r)*(ddi+(sum10 (D t)-2*D t r)*D t i):=by
  have J:=actual_radial_deriv ht hi dS dD
  have first:sum10 (fun k=>part k (fun z=>connection S z k i i) t)=
      deriv (fun z=>connection S z r i i) t:=by
    simpa [part,eq_comm] using sum_single (fun k=>deriv (fun z=>connection S z k i i) t) r
  unfold radialRicci
  simp only [part,if_neg hi,sub_zero,sum10_add,sum10_sub]
  have first' :sum10 (fun k=>if k=r then deriv (fun z=>connection S z k i i) t else 0)=
      deriv (fun z=>connection S z r i i) t:=first
  rw [first',J.deriv]
  simp only [actual_connection (dS t ht)]
  rw [radial_product_trace _ _ hi,radial_cross_trace _ _ hi]
  unfold Ccoef
  ring
#print axioms radial_product_trace
#print axioms radial_cross_trace
#print axioms actual_radial_Ricci_diag
end AdS5CFT4.Moduli.VolumeWarp.BlackDiag
