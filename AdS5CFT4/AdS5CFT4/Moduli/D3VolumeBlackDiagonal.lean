import AdS5CFT4.Moduli.D3VolumeWarpSphere
/-! Ten-dimensional diagonal radial geometry with four independent
external warp entries. This allows an actual different time warp
(the blackening lapse), while retaining the measured round sphere
graph. Verify the actual connection and selected contractions;
the full black external Einstein rows are not needed for the
internal breathing equation. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp.BlackDiag
open Localized Ix Real Finset
open scoped BigOperators
abbrev V:=Ix→ℝ
def sig(i:Ix):ℝ:=match i with
  | x k=>eta k
  | _=>1
theorem sig_sq(i:Ix):sig i*sig i=1:=by cases i<;>simp [sig,eta_sq]
def gDg(S:V)(i j:Ix):ℝ:=if i=j then sig i*E (S i) else 0
def invDg(S:V)(i j:Ix):ℝ:=if i=j then sig i/E (S i) else 0
theorem sum_single (v:V)(k:Ix):
    sum10 (fun j=>if k=j then v j else 0)=v k:=by
  cases k<;>simp [sum10,Finset.sum_ite_eq,Finset.sum_ite_eq',eq_comm]
theorem sum10_congr {u v:V}(h:∀i,u i=v i):sum10 u=sum10 v:=by
  rw [funext h]
theorem sum10_add(u v:V):sum10 (fun i=>u i+v i)=sum10 u+sum10 v:=by
  simp [sum10,sum_add_distrib];ring
theorem sum10_sub(u v:V):sum10 (fun i=>u i-v i)=sum10 u-sum10 v:=by
  simp [sum10,sum_sub_distrib];ring
theorem sum10_mul_right(v:V)(c:ℝ):sum10 (fun i=>v i*c)=sum10 v*c:=by
  simp [sum10,←sum_mul];ring
theorem sum10_mul_left(c:ℝ)(v:V):sum10 (fun i=>c*v i)=c*sum10 v:=by
  simp [sum10,←mul_sum];ring
theorem collapse (S:V)(k:Ix)(v:V):sum10 (fun j=>invDg S k j/2*v j)=
    sig k/E (S k)/2*v k:=by
  have e(j:Ix):invDg S k j/2*v j=if k=j then sig k/E (S k)/2*v j else 0:=by
    unfold invDg;split_ifs <;>simp
  simp_rw [e]
  exact sum_single _ _
def dMetric(S D:V)(i j:Ix):ℝ:=if i=j then sig i*(2*E (S i)*D i) else 0
theorem actual_diag_jet {S D:ℝ→V}{t:ℝ}
    (ds:∀i,HasDerivAt (fun z=>S z i) (D t i) t)(i j:Ix):
    HasDerivAt (fun z=>gDg (S z) i j) (dMetric (S t) (D t) i j) t:=by
  unfold gDg dMetric;split_ifs
  · apply ((E_jet (ds i)).const_mul (sig i)).congr_deriv
    ring
  · exact hasDerivAt_const _ _
def connection (S:ℝ→V)(t:ℝ)(k i j:Ix):ℝ:=
    sum10 (fun p=>invDg (S t) k p/2*(
      part i (fun z=>gDg (S z) p j) t+
      part j (fun z=>gDg (S z) p i) t-
      part p (fun z=>gDg (S z) i j) t))
def connCoeff (S D:V)(k i j:Ix):ℝ:=
    sig k/E (S k)/2*(
      (if i=r then dMetric S D k j else 0)+
      (if j=r then dMetric S D k i else 0)-
      (if k=r then dMetric S D i j else 0))
theorem actual_connection {S D:ℝ→V}{t:ℝ}
    (ds:∀i,HasDerivAt (fun z=>S z i) (D t i) t)(k i j:Ix):
    connection S t k i j=connCoeff (S t) (D t) k i j:=by
  unfold connection connCoeff
  rw [collapse]
  simp [part,(actual_diag_jet ds k j).deriv,(actual_diag_jet ds k i).deriv,
    (actual_diag_jet ds i j).deriv]
theorem conn_symm (S D:V)(k i j:Ix):connCoeff S D k i j=connCoeff S D k j i:=by
  have e:dMetric S D i j=dMetric S D j i:=by
    by_cases h:i=j
    · subst j;rfl
    · unfold dMetric;simp [h,Ne.symm h]
  unfold connCoeff;rw [e];ring
theorem conn_radial(S D:V)(k j:Ix):
    connCoeff S D k r j=if k=j then D j else 0:=by
  by_cases h:k=j
  · subst k
    by_cases hj:j=r
    · subst j;unfold connCoeff dMetric sig;simp [(Epos _).ne']
      field_simp [(Epos _).ne'] <;>ring
    · unfold connCoeff dMetric
      simp only [if_true,if_pos rfl,if_neg hj,zero_sub,add_zero,sub_zero]
      field_simp [(Epos _).ne']
      rw [pow_two,sig_sq,one_mul]
  · have e:¬(k=r∧j=r):=by rintro ⟨a,b⟩;exact h (a.trans b.symm)
    by_cases hk:k=r <;>by_cases hj:j=r <;>simp_all [connCoeff,dMetric]
theorem conn_nonradial (S D:V){i j:Ix}(hi:i≠r)(hj:j≠r)(k:Ix):
    connCoeff S D k i j=if k=r∧i=j then -sig i*E (S i)/E (S r)*D i else 0:=by
  unfold connCoeff dMetric
  by_cases hk:k=r <;>by_cases hij:i=j <;>simp [hk,hij,hi,hj,sig]
  · ring
theorem radial_trace (S D:V):sum10 (fun k=>connCoeff S D k k r)=sum10 D:=by
  apply sum10_congr;intro k
  rw [conn_symm S D k k r,conn_radial,if_pos rfl]
#print axioms actual_diag_jet
#print axioms actual_connection
#print axioms conn_radial
#print axioms conn_nonradial
end AdS5CFT4.Moduli.VolumeWarp.BlackDiag
