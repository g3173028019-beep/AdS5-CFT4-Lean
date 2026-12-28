import AdS5CFT4.Moduli.D3MultiScalarGeometry
noncomputable section
namespace AdS5CFT4.Moduli.Multi.SpatialVolume
open Real Matrix Finset
open StaticScalar (g gDiag sign)
open scoped BigOperators
abbrev S9:=Fin 3 ⊕ Fin 6
def spatialIndex : S9→StaticScalar.Ix := Sum.elim (fun i=>Sum.inl i.succ) Sum.inr
def spatial9(h:ℝ):Matrix S9 S9 ℝ:=(g h).submatrix spatialIndex spatialIndex
def transverse6(h:ℝ):Matrix (Fin 6) (Fin 6) ℝ:=(g h).submatrix Sum.inr Sum.inr
lemma actual_transverse6(h:ℝ):transverse6 h=diagonal (fun _:Fin 6=>sqrt h):=by
 ext i j
 simp [transverse6,g,gDiag,Matrix.diagonal_apply]
lemma actual_spatial9(h:ℝ):spatial9 h=diagonal (Sum.elim (fun _:Fin 3=>(sqrt h)⁻¹) (fun _:Fin 6=>sqrt h)):=by
 ext i j
 cases i <;> cases j <;>
  simp [spatial9,spatialIndex,g,gDiag,sign,Matrix.diagonal_apply,one_div]
theorem actual_det6(h:ℝ):(transverse6 h).det=(sqrt h)^6:=by
 rw [actual_transverse6,det_diagonal]
 simp
theorem actual_det9{h:ℝ}(hp:0<h):(spatial9 h).det=(sqrt h)^3:=by
 rw [actual_spatial9,det_diagonal,Fintype.prod_sum_type]
 simp only [Sum.elim_inl,Sum.elim_inr,Finset.prod_const,Finset.card_univ,Fintype.card_fin,inv_pow]
 field_simp [(sqrt_pos.mpr hp).ne'] <;>ring
def density6(h:ℝ):ℝ:=sqrt (transverse6 h).det
def density9(h:ℝ):ℝ:=sqrt (spatial9 h).det
theorem actual_density6(h:ℝ):density6 h=(sqrt h)^3:=by
 rw [density6,actual_det6]
 change sqrt ((sqrt h)^(3*2:ℕ))=(sqrt h)^3
 rw [pow_mul,sqrt_sq (by positivity)]
theorem actual_density9{h:ℝ}(hp:0<h):density9 h=sqrt ((sqrt h)^3):=by
 rw [density9,actual_det9 hp]
lemma sqrt_scale {r h:ℝ}(rp:0<r):sqrt (r^4*h)=r^2*sqrt h:=by
 rw [sqrt_mul (by positivity),show r^4=(r^2)^2 by ring,sqrt_sq (by positivity)]
theorem scale6 {r h:ℝ}(rp:0<r):density6 (r^4*h)=r^6*density6 h:=by
 rw [actual_density6,actual_density6,sqrt_scale rp]
 ring
theorem scale9 {r h:ℝ}(rp:0<r)(hp:0<h):density9 (r^4*h)=r^3*density9 h:=by
 rw [actual_density9 (by positivity:0<r^4*h),actual_density9 hp,sqrt_scale rp,mul_pow,
  show (r^2)^3=(r^3)^2 by ring,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
#print axioms actual_det9
#print axioms actual_density6
#print axioms scale9
end AdS5CFT4.Moduli.Multi.SpatialVolume
