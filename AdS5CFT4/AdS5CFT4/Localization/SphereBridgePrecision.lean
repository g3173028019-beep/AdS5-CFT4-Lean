import AdS5CFT4.Localization.SphereBridgeArea
/-! # Original matrix-chain quadratic action and exact discrete inverse
The local row comes from the true derivative of the two adjacent
terms in the original Dirichlet chain. For ordered cut areas,
the Brownian covariance is its actual Green inverse, including
the source site's derivative jump. No continuum approximation.
-/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.SphereBridge
def localAction(d e x y z:ℝ):ℝ:=(y-x)^2/(2*d)+(z-y)^2/(2*e)
def row(d e x y z:ℝ):ℝ:=(y-x)/d-(z-y)/e
theorem local_action_derivative(d e x y z:ℝ):
    HasDerivAt (fun w↦localAction d e x w z) (row d e x y z) y:=by
  have A:=(((hasDerivAt_id y).sub_const x).pow 2).div_const (2*d)
  have B:=(((hasDerivAt_const y z).sub (hasDerivAt_id y)).pow 2).div_const (2*e)
  convert A.add B using 1
  · rfl
  · unfold row
    simp [div_eq_mul_inv,mul_inv_rev];ring
theorem actual_row_derivative(d e x y z:ℝ):
    HasDerivAt (fun w↦row d e x w z) (1/d+1/e) y:=by
  have A:=((hasDerivAt_id y).sub_const x).div_const d
  have B:=((hasDerivAt_const y z).sub (hasDerivAt_id y)).div_const e
  convert A.sub B using 1
  · rfl
  · ring
theorem green_left{A a b c t:ℝ}(H:0<A)(D:a<b)(E:b<c)(L:t≤a):
    row (b-a) (c-b) (green A a t) (green A b t) (green A c t)=0:=by
  unfold row green
  rw [min_eq_right L,min_eq_right (L.trans D.le),min_eq_right (L.trans (D.trans E).le)]
  field_simp [H.ne',sub_ne_zero.mpr D.ne',sub_ne_zero.mpr E.ne'] <;>ring
theorem green_right{A a b c t:ℝ}(H:0<A)(D:a<b)(E:b<c)(L:c≤t):
    row (b-a) (c-b) (green A a t) (green A b t) (green A c t)=0:=by
  unfold row green
  rw [min_eq_left ((D.trans E).le.trans L),min_eq_left (E.le.trans L),min_eq_left L]
  field_simp [H.ne',sub_ne_zero.mpr D.ne',sub_ne_zero.mpr E.ne'] <;>ring
theorem green_center{A a b c:ℝ}(H:0<A)(D:a<b)(E:b<c):
    row (b-a) (c-b) (green A a b) (green A b b) (green A c b)=1:=by
  unfold row green
  rw [min_eq_left D.le,min_self,min_eq_right E.le]
  field_simp [H.ne',sub_ne_zero.mpr D.ne',sub_ne_zero.mpr E.ne'] <;>ring
theorem mask_step{m:ℕ}(i j:Fin m):
    mask (i.val+1) j-mask i.val j=if j=i then 1 else 0:=by
  unfold mask
  by_cases H:j=i
  · subst j;simp
  · have N:j.val≠i.val:=fun E↦H (Fin.ext E)
    rw [if_neg H]
    split_ifs <;>norm_num <;>omega
theorem area_step{m:ℕ}(d:Fin m→ℝ)(i:Fin m):
    area d (i.val+1)-area d i.val=d i:=by
  unfold area
  rw [←sum_sub_distrib]
  simp_rw [←mul_sub,mask_step,mul_ite,mul_zero,mul_one]
  simp
theorem actual_area_increase{m:ℕ}{d:Fin m→ℝ}(D:∀j,0<d j)(i:Fin m):
    area d i.val<area d (i.val+1):=by linarith only [area_step d i,D i]
theorem actual_green_inverse{m:ℕ}(d:Fin m→ℝ)(D:∀j,0<d j)
    (i:ℕ)(I:0 < i)(J:i < m)(j:ℕ):
    row (d ⟨i-1,by omega⟩) (d ⟨i,J⟩)
      (green (totalArea d) (area d (i-1)) (area d j))
      (green (totalArea d) (area d i) (area d j))
      (green (totalArea d) (area d (i+1)) (area d j))=
      if i=j then 1 else 0:=by
  have H:0<totalArea d:=total_pos (by omega : 0<m) D
  let a:=area d (i-1)
  let b:=area d i
  let c:=area d (i+1)
  have L:b-a=d ⟨i-1,by omega⟩:=by
    have E:=area_step d ⟨i-1,by omega⟩
    change area d (i-1+1)-area d (i-1)=_ at E
    rwa [show i-1+1=i by omega] at E
  have U:c-b=d ⟨i,J⟩:=area_step d ⟨i,J⟩
  have P:a<b:=by linarith only [L,D ⟨i-1,by omega⟩]
  have Q:b<c:=by linarith only [U,D ⟨i,J⟩]
  rw [←L,←U]
  rcases lt_trichotomy j i with HJ|HJ|HJ
  · rw [if_neg HJ.ne']
    exact green_left H P Q (area_mono (fun i↦(D i).le) (by omega))
  · subst j;rw [if_pos rfl];exact green_center H P Q
  · rw [if_neg HJ.ne]
    exact green_right H P Q (area_mono (fun i↦(D i).le) (by omega))
#print axioms local_action_derivative
#print axioms actual_green_inverse
end AdS5CFT4.Localization.SphereBridge
